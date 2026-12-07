-- Prove2me | Theorems.hex_66.hex_da.Thm_FoxmanQFT_lemma_6_6
-- name    : FoxmanQFT.lemma_6_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:20:55.313506+00:00
-- url     : https://prove2.me/theorems/66da783b-cc41-59cd-99f9-e6f5d2e0aa2e
-- title:
--   Lemma 6.6 — swap generators act by controlled irreps
-- statement:
--   There are absolute constants $C,k$ such that for $A\in\{B_n(d),B_{r,s}(d),P_n(d)\}$ (paper's basis), $\delta=d^{-1/2}|A|\le1/2$, every swap generator $s_i$ of $A$ and $0<\varepsilon\le1$, the maps
--   $$\widetilde{\mathrm{FT}}_A|a\rangle\mapsto\widetilde{\mathrm{FT}}_A|s_ia\rangle,\qquad\widetilde{\mathrm{FT}}_A|a\rangle\mapsto\widetilde{\mathrm{FT}}_A|as_i\rangle\qquad\text{(6.51)}$$
--   are performed up to operator norm error $O(\mathrm{poly}(|A|)(\delta+\varepsilon))$ by a controlled-$\rho(s_i)$ gate on the row, resp. column, register. For $B_{r,s}(d)$, whose orthogonal-form phases along the chain (5.24) the paper does not determine, clause 1 holds for every orthogonal-form adapted basis along (5.24) with the labels of Theorem 4.15, and clause 2 for some such basis, fixed before $\varepsilon$ and $i$:
--
--   1. the exact controlled gate differs from the map by at most $C|A|^k\delta$ on $\mathrm{span}\,\widetilde{\mathrm{FT}}_A(\mathcal B(A))$;
--   2. the controlled gate is implemented to error $C|A|^k\varepsilon$ by circuits of $\tilde O(n(n+\log d+\log1/\varepsilon))$ gates for $B_n(d)$, $B_{r,s}(d)$ ((5.28), (5.29)) and $\tilde O(n^{5/2}(n+\log d+\log1/\varepsilon))$ gates for $P_n(d)$ (5.30).
--
--   Differences from the source:
--   - reading: quantum circuits, gate complexity, `implemented to operator norm error` (no model fixed, p. 14, p. 36) → circuits of arbitrary one- and two-qubit unitary gates; gate complexity = number of gates; |σ,P,Q⟩ stored by the bit strings of P and Q, all other qubits |0⟩ before and after; `implemented to error η` = ‖U J_in − J_out X‖_∞ ≤ η; reason: the cost model of the captain brief; arbitrary two-qubit gates make the log(1/ε) dependence meaningful
--   - reading: Õ(f), hiding polylog(n), poly log log d, poly log log(1/ε) (p. 36) → C·f·log(2+f)^k with absolute C, k quantified before every parameter; reason: explicit form of the paper's soft-O; log(2+f)^k dominates the hidden factors
--   - reading: O(poly(|A|)·x) → C·|A|^k·x with absolute C, k quantified before n, r, s, d, ε; reason: explicit constants, uniform over the families as the paper's O(·) is
--   - reading: δ = d^{−1/2}|A| with d ≫ poly(|A|) (pp. 29, 68) → hypothesis d^{−1/2}|A| ≤ 1/2; reason: the regime the proofs need (Lemma A.4 needs ε < 1); the paper's O-bounds are asymptotic in it
--   - reading: `gate complexities asymptotically equivalent to Lemma 5.5` → the counts (5.28)–(5.30) stated in the lemma; reason: Lemma 5.5 is excluded from the mission (veto V2); its counts enter here
--   - reading: error O(poly(|A|)(δ+ε)) of the whole step → C|A|^kδ for the exact gate on the span plus C|A|^kε for its implementation; reason: the sum is the paper's bound; the split is the paper's own (Section 6.4 and Lemma 5.5)
--   - reading: controlled-ρ(s_i) on the column register → |ρ,P,Q⟩ ↦ Σ_R ρ(s_i)_{QR}|ρ,P,R⟩; reason: the paper applies ρ(s_i^op) = ρ(s_i)†; in the orthogonal form these coincide for swaps
--   - reading: the subalgebra adapted basis of Section 5.3 in the orthogonal form of Section 5.4, with the matrix entries of Appendix D → for B_n(d), P_n(d), P_{n−1/2}(d): every adapted (GTSystem) basis that is in the orthogonal form, carries the labels of Thms 4.12–4.15 (`…Pin`) and has the Appendix-D signs (`BrauerSign`, `PartitionSign`); reason: Section 5.4 fixes the path vectors only up to a phase per Bratteli edge; the sign predicates encode the nonnegative entries (D.2), (D.7), those of Lemma D.5 and the swap entries of (D.52) on two-box squares, and they fix every phase the Fourier transform sees (MODERATION_NOTES.md, Conventions 2)
--   - encoding: B_{r,s}(d), n = r + s → r ≤ s; reason: the paper's own WLOG for the chain (5.24), p. 35
--   - generalization: clause 1 for B_{r,s}(d) in the paper's orthogonal form along (5.24) → clause 1 for every orthogonal-form adapted basis along (5.24) with the labels of Thm 4.15 (`IsWalledOrthoBasis`); reason: the statement does not depend on the phase of a path vector, and the paper's walled basis, whatever its phases, is one such basis (Appendix D.2, p. 60, does not fix the phases along (5.24))
--   - reading: clause 2 (circuits for the controlled ρ(s_i) gates) for B_{r,s}(d) in the paper's orthogonal form along (5.24) → for some orthogonal-form adapted basis along (5.24) with the labels of Thm 4.15 (`IsWalledOrthoBasis`), chosen before ε and i; reason: the paper does not determine the phases of that basis: Appendix D.2 (p. 60) applies (D.12)–(D.15), written in [GBO23] for the chain (D.10) where s_i and e_r act between consecutive levels, to the chain (5.24), where the swaps of two left or two right columns and e_r do not; the claim over every basis of the class is not the paper's (a poly-size circuit cannot produce arbitrary edge phases), so the circuit is asserted for one basis of the class
-- source:
--   Foxman, Nehoran, Ding, Efficient Quantum Fourier Transforms For Semisimple Algebras, arXiv:2605.05337v2, Lemma 6.6, p. 46

import Definitions.hex_e3.hex_6b.Def_FoxmanQFT_Section6

namespace FoxmanQFT

open SemisimpleQFT Matrix

/-- Lemma 6.6 (arXiv:2605.05337v2, p. 46). There are absolute constants `C, k` such that for
`A ∈ {B_n(d), B_{r,s}(d), P_n(d)}` (paper's basis, `d` in the semisimple range, regime
`δ = d^{-1/2} |A| ≤ 1/2`; for `B_{r,s}(d)`, whose orthogonal-form phases along the chain (5.24)
the paper does not fix, clause 1 for every orthogonal-form adapted basis with the labels of
Theorem 4.15 and clause 2 for some such basis, chosen independently of `ε` and `i`), every swap
generator `s_i` of `A` and every `0 < ε ≤ 1`, the maps
`F̃T_A|a⟩ ↦ F̃T_A|s_i a⟩` and `F̃T_A|a⟩ ↦ F̃T_A|a s_i⟩` (6.51) are performed up to operator norm
error `O(poly(|A|) (δ + ε))` by applying a controlled-`ρ(s_i)` gate to the row, resp. column,
register:
1. the exact controlled gate agrees with the map on `span F̃T_A(B(A))` up to `C |A|^k δ` (in
   operator norm on that span);
2. the controlled gate is implemented to error `C |A|^k ε` by circuits with the gate complexities
   of Lemma 5.5: `Õ(n (n + log d + log(1/ε)))` for `B_n(d)` (5.28) and `B_{r,s}(d)` (5.29),
   `Õ(n^{5/2} (n + log d + log(1/ε)))` for `P_n(d)` (5.30). -/
theorem lemma_6_6 :
    ∃ (C : ℝ) (k : ℕ),
      (∀ (n d : ℕ) (ε : ℝ), n < d → 0 < ε → ε ≤ 1 →
        (Nat.card (brauerLevel n (n)) : ℝ) / Real.sqrt d ≤ 1 / 2 →
        ∀ G : ChainGT (n) (brauerLevel n) d (brauerBratteli n), IsPaperBasisBrauer G →
        ∀ (i : ℕ) (D : brauerLevel n (n)), 1 ≤ i → i + 1 ≤ n → D.1 = swapGen n i →
          (∀ v : brauerLevel n (n) → ℂ,
            vnorm (ctrlRow (G.F (n) le_rfl) (repAt G (n) le_rfl D) *ᵥ ((G.F (n) le_rfl).FTtilde (diagBasis (brauerLevel n (n)) d) *ᵥ v) - (G.F (n) le_rfl).FTtilde (diagBasis (brauerLevel n (n)) d) *ᵥ (leftPerm _ D.1 *ᵥ v)) ≤
              C * (Nat.card (brauerLevel n (n)) : ℝ) ^ k * ((Nat.card (brauerLevel n (n)) : ℝ) / Real.sqrt d) * vnorm ((G.F (n) le_rfl).FTtilde (diagBasis (brauerLevel n (n)) d) *ᵥ v)) ∧
          (∀ v : brauerLevel n (n) → ℂ,
            vnorm (ctrlCol (G.F (n) le_rfl) (repAt G (n) le_rfl D) *ᵥ ((G.F (n) le_rfl).FTtilde (diagBasis (brauerLevel n (n)) d) *ᵥ v) - (G.F (n) le_rfl).FTtilde (diagBasis (brauerLevel n (n)) d) *ᵥ (rightPerm _ D.1 *ᵥ v)) ≤
              C * (Nat.card (brauerLevel n (n)) : ℝ) ^ k * ((Nat.card (brauerLevel n (n)) : ℝ) / Real.sqrt d) * vnorm ((G.F (n) le_rfl).FTtilde (diagBasis (brauerLevel n (n)) d) *ᵥ v)) ∧
          (∃ (w : ℕ) (c : QAlgorithms.Circuit localGates w),
            (c.size : ℝ) ≤ softO C k ((n : ℝ) * ((n : ℝ) + Real.log d + Real.log (1 / ε))) ∧
            Implements w c (fourierBits shapeBits (G.F (n) le_rfl)) (fourierBits shapeBits (G.F (n) le_rfl))
              (ctrlRow (G.F (n) le_rfl) (repAt G (n) le_rfl D)) (C * (Nat.card (brauerLevel n (n)) : ℝ) ^ k * ε)) ∧
          (∃ (w : ℕ) (c : QAlgorithms.Circuit localGates w),
            (c.size : ℝ) ≤ softO C k ((n : ℝ) * ((n : ℝ) + Real.log d + Real.log (1 / ε))) ∧
            Implements w c (fourierBits shapeBits (G.F (n) le_rfl)) (fourierBits shapeBits (G.F (n) le_rfl))
              (ctrlCol (G.F (n) le_rfl) (repAt G (n) le_rfl D)) (C * (Nat.card (brauerLevel n (n)) : ℝ) ^ k * ε))) ∧
      (∀ (r s d : ℕ), r ≤ s → r + s < d + 2 →
        (Nat.card (walledLevel r (r + s) (r + s)) : ℝ) / Real.sqrt d ≤ 1 / 2 →
        (∀ G : ChainGT (r + s) (walledLevel r (r + s)) d (walledBratteli r (r + s)), IsWalledOrthoBasis G →
          ∀ (i : ℕ) (D : walledLevel r (r + s) (r + s)), 1 ≤ i → i + 1 ≤ r + s → i ≠ r → D.1 = swapGen (r + s) i →
            (∀ v : walledLevel r (r + s) (r + s) → ℂ,
              vnorm (ctrlRow (G.F (r + s) le_rfl) (repAt G (r + s) le_rfl D) *ᵥ ((G.F (r + s) le_rfl).FTtilde (diagBasis (walledLevel r (r + s) (r + s)) d) *ᵥ v) - (G.F (r + s) le_rfl).FTtilde (diagBasis (walledLevel r (r + s) (r + s)) d) *ᵥ (leftPerm _ D.1 *ᵥ v)) ≤
                C * (Nat.card (walledLevel r (r + s) (r + s)) : ℝ) ^ k * ((Nat.card (walledLevel r (r + s) (r + s)) : ℝ) / Real.sqrt d) * vnorm ((G.F (r + s) le_rfl).FTtilde (diagBasis (walledLevel r (r + s) (r + s)) d) *ᵥ v)) ∧
            (∀ v : walledLevel r (r + s) (r + s) → ℂ,
              vnorm (ctrlCol (G.F (r + s) le_rfl) (repAt G (r + s) le_rfl D) *ᵥ ((G.F (r + s) le_rfl).FTtilde (diagBasis (walledLevel r (r + s) (r + s)) d) *ᵥ v) - (G.F (r + s) le_rfl).FTtilde (diagBasis (walledLevel r (r + s) (r + s)) d) *ᵥ (rightPerm _ D.1 *ᵥ v)) ≤
                C * (Nat.card (walledLevel r (r + s) (r + s)) : ℝ) ^ k * ((Nat.card (walledLevel r (r + s) (r + s)) : ℝ) / Real.sqrt d) * vnorm ((G.F (r + s) le_rfl).FTtilde (diagBasis (walledLevel r (r + s) (r + s)) d) *ᵥ v))) ∧
        (∃ G : ChainGT (r + s) (walledLevel r (r + s)) d (walledBratteli r (r + s)), IsWalledOrthoBasis G ∧
          ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
          ∀ (i : ℕ) (D : walledLevel r (r + s) (r + s)), 1 ≤ i → i + 1 ≤ r + s → i ≠ r → D.1 = swapGen (r + s) i →
            (∃ (w : ℕ) (c : QAlgorithms.Circuit localGates w),
              (c.size : ℝ) ≤ softO C k (((r + s : ℕ) : ℝ) * (((r + s : ℕ) : ℝ) + Real.log d + Real.log (1 / ε))) ∧
              Implements w c (fourierBits pairBits (G.F (r + s) le_rfl)) (fourierBits pairBits (G.F (r + s) le_rfl))
                (ctrlRow (G.F (r + s) le_rfl) (repAt G (r + s) le_rfl D)) (C * (Nat.card (walledLevel r (r + s) (r + s)) : ℝ) ^ k * ε)) ∧
            (∃ (w : ℕ) (c : QAlgorithms.Circuit localGates w),
              (c.size : ℝ) ≤ softO C k (((r + s : ℕ) : ℝ) * (((r + s : ℕ) : ℝ) + Real.log d + Real.log (1 / ε))) ∧
              Implements w c (fourierBits pairBits (G.F (r + s) le_rfl)) (fourierBits pairBits (G.F (r + s) le_rfl))
                (ctrlCol (G.F (r + s) le_rfl) (repAt G (r + s) le_rfl D)) (C * (Nat.card (walledLevel r (r + s) (r + s)) : ℝ) ^ k * ε)))) ∧
      (∀ (n d : ℕ) (ε : ℝ), 2 * n < d + 2 → 0 < ε → ε ≤ 1 →
        (Nat.card (partitionLevel n (2 * n)) : ℝ) / Real.sqrt d ≤ 1 / 2 →
        ∀ G : ChainGT (2 * n) (partitionLevel n) d (partitionBratteli n), IsPaperBasisPartition G →
        ∀ (i : ℕ) (D : partitionLevel n (2 * n)), 1 ≤ i → i + 1 ≤ n → D.1 = swapGen n i →
          (∀ v : partitionLevel n (2 * n) → ℂ,
            vnorm (ctrlRow (G.F (2 * n) le_rfl) (repAt G (2 * n) le_rfl D) *ᵥ ((G.F (2 * n) le_rfl).FTtilde (diagBasis (partitionLevel n (2 * n)) d) *ᵥ v) - (G.F (2 * n) le_rfl).FTtilde (diagBasis (partitionLevel n (2 * n)) d) *ᵥ (leftPerm _ D.1 *ᵥ v)) ≤
              C * (Nat.card (partitionLevel n (2 * n)) : ℝ) ^ k * ((Nat.card (partitionLevel n (2 * n)) : ℝ) / Real.sqrt d) * vnorm ((G.F (2 * n) le_rfl).FTtilde (diagBasis (partitionLevel n (2 * n)) d) *ᵥ v)) ∧
          (∀ v : partitionLevel n (2 * n) → ℂ,
            vnorm (ctrlCol (G.F (2 * n) le_rfl) (repAt G (2 * n) le_rfl D) *ᵥ ((G.F (2 * n) le_rfl).FTtilde (diagBasis (partitionLevel n (2 * n)) d) *ᵥ v) - (G.F (2 * n) le_rfl).FTtilde (diagBasis (partitionLevel n (2 * n)) d) *ᵥ (rightPerm _ D.1 *ᵥ v)) ≤
              C * (Nat.card (partitionLevel n (2 * n)) : ℝ) ^ k * ((Nat.card (partitionLevel n (2 * n)) : ℝ) / Real.sqrt d) * vnorm ((G.F (2 * n) le_rfl).FTtilde (diagBasis (partitionLevel n (2 * n)) d) *ᵥ v)) ∧
          (∃ (w : ℕ) (c : QAlgorithms.Circuit localGates w),
            (c.size : ℝ) ≤ softO C k ((n : ℝ) ^ ((5 : ℝ) / 2) * ((n : ℝ) + Real.log d + Real.log (1 / ε))) ∧
            Implements w c (fourierBits shapeBits (G.F (2 * n) le_rfl)) (fourierBits shapeBits (G.F (2 * n) le_rfl))
              (ctrlRow (G.F (2 * n) le_rfl) (repAt G (2 * n) le_rfl D)) (C * (Nat.card (partitionLevel n (2 * n)) : ℝ) ^ k * ε)) ∧
          (∃ (w : ℕ) (c : QAlgorithms.Circuit localGates w),
            (c.size : ℝ) ≤ softO C k ((n : ℝ) ^ ((5 : ℝ) / 2) * ((n : ℝ) + Real.log d + Real.log (1 / ε))) ∧
            Implements w c (fourierBits shapeBits (G.F (2 * n) le_rfl)) (fourierBits shapeBits (G.F (2 * n) le_rfl))
              (ctrlCol (G.F (2 * n) le_rfl) (repAt G (2 * n) le_rfl D)) (C * (Nat.card (partitionLevel n (2 * n)) : ℝ) ^ k * ε))) := by sorry

end FoxmanQFT
