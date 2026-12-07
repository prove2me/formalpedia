-- Prove2me | Theorems.hex_ca.hex_2e.Thm_FoxmanQFT_lemma_6_7
-- name    : FoxmanQFT.lemma_6_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:21:09.445108+00:00
-- url     : https://prove2.me/theorems/ca2e2c6d-1206-5510-905a-664cff9cfc7b
-- title:
--   Lemma 6.7 — contraction extension for $B_n(d)$
-- statement:
--   There are absolute constants $C,k$ such that for $B=B_{n-2}(d)\subseteq A=B_n(d)$ (paper's basis, $\delta=d^{-1/2}|A|\le1/2$), the map
--   $$F(A,B)\,\widetilde{\mathrm{FT}}_B|D\rangle=\widetilde{\mathrm{FT}}_A|De_{n-1}\rangle\qquad(D\in\mathcal D(B),\ \mathrm{pn}(D)=0)\qquad\text{(6.52)}$$
--   is implemented up to operator norm error $C|A|^k\delta$ by
--   $$\tilde F(A,B)|\varnothing,P,Q\rangle=|\varnothing,P\circ\square\circ\varnothing,Q\circ\square\circ\varnothing\rangle.\qquad\text{(6.53)}$$
--
--   Differences from the source:
--   - reading: O(poly(|A|)·x) → C·|A|^k·x with absolute C, k quantified before n, r, s, d, ε; reason: explicit constants, uniform over the families as the paper's O(·) is
--   - reading: δ = d^{−1/2}|A| with d ≫ poly(|A|) (pp. 29, 68) → hypothesis d^{−1/2}|A| ≤ 1/2; reason: the regime the proofs need (Lemma A.4 needs ε < 1); the paper's O-bounds are asymptotic in it
--   - reading: `the isometry F(...)` defined on Fourier states of basis elements → the linear map on the span of these states given by the displayed values, error measured on that span as ‖F̃v − Fv‖₂ ≤ η‖v‖₂ for every linear combination v; reason: F is defined only on these states and is not asserted to be an isometry
--   - reading: F̃ given on the states |∅,P,Q⟩ → F̃ = 0 on the states with σ ≠ ∅; reason: any extension; the span of the inputs lies in the ∅ sector up to O(poly(|A|)δ) (Theorem 4.26)
--   - encoding: the members of a chain on their own columns → all members inside n columns, missing columns being vertical strands; pn(D) = 0 in B_k ↔ pn = (number of strands) in n columns; reason: an isomorphic copy; scales and Fourier norms agree (n − cc(D) is unchanged by adding strands)
--   - reading: the subalgebra adapted basis of Section 5.3 in the orthogonal form of Section 5.4, with the matrix entries of Appendix D → for B_n(d), P_n(d), P_{n−1/2}(d): every adapted (GTSystem) basis that is in the orthogonal form, carries the labels of Thms 4.12–4.15 (`…Pin`) and has the Appendix-D signs (`BrauerSign`, `PartitionSign`); reason: Section 5.4 fixes the path vectors only up to a phase per Bratteli edge; the sign predicates encode the nonnegative entries (D.2), (D.7), those of Lemma D.5 and the swap entries of (D.52) on two-box squares, and they fix every phase the Fourier transform sees (MODERATION_NOTES.md, Conventions 2)
-- source:
--   Foxman, Nehoran, Ding, Efficient Quantum Fourier Transforms For Semisimple Algebras, arXiv:2605.05337v2, Lemma 6.7, p. 46

import Definitions.hex_e3.hex_6b.Def_FoxmanQFT_Section6

namespace FoxmanQFT

open SemisimpleQFT Matrix

/-- Lemma 6.7 (arXiv:2605.05337v2, p. 46). There are absolute constants `C, k` such that for
`B = B_{n-2}(d) ⊆ A = B_n(d)` (written with `n + 2` columns; paper's basis along the chain (5.23);
`d` in the semisimple range; regime `δ = d^{-1/2} |A| ≤ 1/2`): the map
`F(A, B) F̃T_B|D⟩ = F̃T_A|D e_{n-1}⟩` (6.52), for the diagrams `D ∈ B` with `pn(D) = 0` (inside
`B_n(d)`, `D` has the two strands of the columns `n - 1, n` and propagating number `2`), extended
linearly to their span, is implemented up to operator norm error `C |A|^k δ` by the map
`F̃(A, B)|∅, P, Q⟩ = |∅, P∘□∘∅, Q∘□∘∅⟩` (6.53): for every linear combination
`v = Σ_D c_D F̃T_B|D⟩`, `‖F̃ v - Σ_D c_D F̃T_A|D e_{n-1}⟩‖₂ ≤ C |A|^k δ ‖v‖₂`. -/
theorem lemma_6_7 :
    ∃ (C : ℝ) (k : ℕ), ∀ (n d : ℕ), n + 2 < d →
      (Nat.card (brauerLevel (n + 2) (n + 2)) : ℝ) / Real.sqrt d ≤ 1 / 2 →
      ∀ G : ChainGT (n + 2) (brauerLevel (n + 2)) d (brauerBratteli (n + 2)),
        IsPaperBasisBrauer G →
      ∀ (f : {D : brauerLevel (n + 2) n // pn D.1 = 2} → brauerLevel (n + 2) (n + 2)),
        (∀ D, (f D).1 = comp D.1.1 (contrGen (n + 2) (n + 1) (n + 2))) →
      ∀ c : {D : brauerLevel (n + 2) n // pn D.1 = 2} → ℂ,
        vnorm (extendEmpty (G.F (n + 2) le_rfl) (G.F n (Nat.le_add_right n 2)) Shape.size
              (Nat.le_add_right n 2) *ᵥ
            combo ((G.F n (Nat.le_add_right n 2)).FTtilde (diagBasis (brauerLevel (n + 2) n) d))
              c (fun D => D.1) -
          combo ((G.F (n + 2) le_rfl).FTtilde (diagBasis (brauerLevel (n + 2) (n + 2)) d)) c f) ≤
        C * (Nat.card (brauerLevel (n + 2) (n + 2)) : ℝ) ^ k *
          ((Nat.card (brauerLevel (n + 2) (n + 2)) : ℝ) / Real.sqrt d) *
          vnorm (combo ((G.F n (Nat.le_add_right n 2)).FTtilde
            (diagBasis (brauerLevel (n + 2) n) d)) c (fun D => D.1)) := by sorry

end FoxmanQFT
