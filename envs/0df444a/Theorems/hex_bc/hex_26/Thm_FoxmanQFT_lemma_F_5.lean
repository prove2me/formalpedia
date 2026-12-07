-- Prove2me | Theorems.hex_bc.hex_26.Thm_FoxmanQFT_lemma_F_5
-- name    : FoxmanQFT.lemma_F_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:21:20.579457+00:00
-- url     : https://prove2.me/theorems/bc2668ae-e6d0-517b-b958-c2587ffff3ea
-- title:
--   Lemma F.5 — gate cost of Algorithm 2
-- statement:
--   There are absolute constants $C,k$ such that for $B=P_{n-1}(d)\subseteq A=P_{n-1/2}(d)$ (paper's basis, $n\ge2$) and $0<\varepsilon\le1$, the operator $\tilde H_1$ of Algorithm 2,
--   $$\tilde H_1|\rho,P,Q\rangle=\sum_{R\sim_{2n-2}P}\alpha_R|\tau,R\circ\tau,Q\circ\tau\rangle,\qquad\tau=P(2n-3),\ \alpha_R=\sqrt{\tau(b_{n-1})_{R\circ\tau,R\circ\tau}},$$
--   can be implemented to operator norm error $C\,\varepsilon\,|A|$ with $\tilde O(n^{3/2}(n+\log d+\log(1/\varepsilon)))$ gates; the same holds for $\tilde H_2$ (rows and columns exchanged).
--
--   Differences from the source:
--   - reading: quantum circuits, gate complexity, `implemented to operator norm error` (no model fixed, p. 14, p. 36) → circuits of arbitrary one- and two-qubit unitary gates; gate complexity = number of gates; |σ,P,Q⟩ stored by the bit strings of P and Q, all other qubits |0⟩ before and after; `implemented to error η` = ‖U J_in − J_out X‖_∞ ≤ η; reason: the cost model of the captain brief; arbitrary two-qubit gates make the log(1/ε) dependence meaningful
--   - reading: Õ(f), hiding polylog(n), poly log log d, poly log log(1/ε) (p. 36) → C·f·log(2+f)^k with absolute C, k quantified before every parameter; reason: explicit form of the paper's soft-O; log(2+f)^k dominates the hidden factors
--   - reading: O(ε·|A|) → C ε |A| with an absolute C; reason: explicit absolute constant in place of the O-notation
--   - reading: H̃_1 defined by Algorithm 2 through some unitary U_{Q(2n−2)} with (F.39) → the operator with the nonnegative amplitudes α_R = √(τ(b_{n−1})_{RR}) of (F.40); reason: |ψ[P]⟩ is fixed up to a phase; (F.40) computes the α_R as square roots, and they are nonnegative under the sign convention for λ(b_i)
--   - generalization: H̃_1 → H̃_1 and H̃_2; reason: the proof of Lemma F.4 uses the same bound for H̃_2 (`the proof for H_2 will be the same`)
--   - encoding: P_{n−1}(d) ⊆ P_{n−1/2}(d) with level 2n−3 → stated for P_n(d) ⊆ P_{n+1/2}(d) with n ≥ 1; reason: level 2n − 3 exists only for n ≥ 2
--   - reading: the subalgebra adapted basis of Section 5.3 in the orthogonal form of Section 5.4, with the matrix entries of Appendix D → for B_n(d), P_n(d), P_{n−1/2}(d): every adapted (GTSystem) basis that is in the orthogonal form, carries the labels of Thms 4.12–4.15 (`…Pin`) and has the Appendix-D signs (`BrauerSign`, `PartitionSign`); reason: Section 5.4 fixes the path vectors only up to a phase per Bratteli edge; the sign predicates encode the nonnegative entries (D.2), (D.7), those of Lemma D.5 and the swap entries of (D.52) on two-box squares, and they fix every phase the Fourier transform sees (MODERATION_NOTES.md, Conventions 2)
-- source:
--   Foxman, Nehoran, Ding, Efficient Quantum Fourier Transforms For Semisimple Algebras, arXiv:2605.05337v2, Lemma F.5, p. 73

import Definitions.hex_e3.hex_6b.Def_FoxmanQFT_Section6

namespace FoxmanQFT

open SemisimpleQFT Matrix

/-- Lemma F.5 (arXiv:2605.05337v2, p. 73). There are absolute constants `C, k` such that for
`B = P_{n-1}(d) ⊆ A = P_{n-1/2}(d)` (written with `n + 1` in place of `n`, `n ≥ 1` so that the level
`2n - 3` of the paper exists; paper's basis along the chain (5.23); `d` in the semisimple range) and
every `0 < ε ≤ 1`, the operator `H̃_1` of Algorithm 2 (with the nonnegative amplitudes
`α_R = √(τ(b_{n-1})_{R∘τ,R∘τ})` of (F.40) for `|ψ[P]⟩`) can be implemented to operator norm error
`C ε |A|` with `Õ(n^{3/2} (n + log d + log(1/ε)))` gates; the same holds for `H̃_2` (rows and columns
exchanged), as used in the proof of Lemma F.4. -/
theorem lemma_F_5 :
    ∃ (C : ℝ) (k : ℕ), ∀ (n d : ℕ) (ε : ℝ), 1 ≤ n → 2 * (n + 1) < d + 2 → 0 < ε → ε ≤ 1 →
      ∀ G : ChainGT (2 * n + 1) (partitionLevel (n + 1)) d (partitionBratteli (n + 1)), IsPaperBasisPartition G →
      ∀ Db : partitionLevel (n + 1) (2 * n + 1), Db.1 = bridgeGen (n + 1) n →
      (∃ (w : ℕ) (c : QAlgorithms.Circuit localGates w),
        (c.size : ℝ) ≤ softO C k (((n + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) * (((n + 1 : ℕ) : ℝ) + Real.log d + Real.log (1 / ε))) ∧
        Implements w c (fourierBits shapeBits (G.F (2 * n) (by omega)))
          (fourierBits shapeBits (G.F (2 * n + 1) le_rfl))
          (algTwoH1 (G.F (2 * n + 1) le_rfl) (G.F (2 * n) (by omega)) (repAt G (2 * n + 1) le_rfl Db))
          (C * ε * (Nat.card (partitionLevel (n + 1) (2 * n + 1)) : ℝ))) ∧
      (∃ (w : ℕ) (c : QAlgorithms.Circuit localGates w),
        (c.size : ℝ) ≤ softO C k (((n + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) * (((n + 1 : ℕ) : ℝ) + Real.log d + Real.log (1 / ε))) ∧
        Implements w c (fourierBits shapeBits (G.F (2 * n) (by omega)))
          (fourierBits shapeBits (G.F (2 * n + 1) le_rfl))
          (algTwoH2 (G.F (2 * n + 1) le_rfl) (G.F (2 * n) (by omega)) (repAt G (2 * n + 1) le_rfl Db))
          (C * ε * (Nat.card (partitionLevel (n + 1) (2 * n + 1)) : ℝ))) := by sorry

end FoxmanQFT
