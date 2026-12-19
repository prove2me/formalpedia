-- Prove2me | Theorems.hex_83.hex_ef.Thm_AxiomaticProportionality_proposition_3_monotone_pjr_refines_pjr_plus
-- name    : AxiomaticProportionality.proposition_3_monotone_pjr_refines_pjr_plus
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:37:14.39646+00:00
-- url     : https://prove2.me/theorems/83ef2b27-b883-5d90-9262-420077084ac9
-- title:
--   Proposition 3 — monotone refinements of PJR refine PJR+
-- statement:
--   If $f\subseteq\mathrm{PJR}$ and $f$ satisfies monotonicity, then $f\subseteq\mathrm{PJR+}$.
--
--   Differences from the source:
--   - encoding: instances I = (N, A, C, k) with N = [n] (n ∈ ℕ⁺), a finite candidate set C, ballots A_i ⊆ C, k ∈ ℕ⁺ and m ≥ k; restrictions I|C′ for |C′| ≥ k → Instance with voters Fin n (0 < n), candidates a Finset ℕ, A i ⊆ C, 0 < k ≤ |C|; a ProportionalityNotion bundles f(I) ⊆ (C choose k); I.restrict C′ h takes the proof h : k ≤ |C′| as a quantified hypothesis; reason: every finite candidate set is in bijection with a finite set of naturals and every renaming is expressible, so the instance class is the same up to relabelling; the size proof always exists where it is quantified
--   - encoding: rational thresholds |N′| ≥ ℓn/k, |N′| ≥ |T|n/k, |N′| > ℓn/(k+1) → ℓ·n ≤ k·|N′|, |T|·n ≤ k·|N′|, ℓ·n < (k+1)·|N′| in ℕ; reason: k > 0, so cross-multiplication is an equivalence
-- source:
--   Dong, Peters, An Axiomatic Analysis of Proportionality Notions in Approval-Based Multiwinner Voting, arXiv:2605.04612v1, Proposition 3, printed p. 11 (PDF p. 12); proof printed pp. 21–22

import Mathlib
import Definitions.hex_a6.hex_c0.Def_AxiomaticProportionality_Axioms
import Definitions.hex_de.hex_f9.Def_AxiomaticProportionality_JRNotions

namespace AxiomaticProportionality

/-- **Proposition 3** (arXiv:2605.04612v1, printed p. 11, PDF p. 12; proof printed pp. 21–22).
If `f ⊆ PJR` and `f` satisfies monotonicity, then `f ⊆ PJR+`. -/
theorem proposition_3_monotone_pjr_refines_pjr_plus (f : ProportionalityNotion)
    (hf : Refines f PJR) (hm : Monotonicity f) : Refines f PJRPlus := by sorry

end AxiomaticProportionality
