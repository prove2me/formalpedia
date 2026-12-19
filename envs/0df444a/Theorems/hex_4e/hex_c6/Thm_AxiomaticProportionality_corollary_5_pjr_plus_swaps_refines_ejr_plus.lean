-- Prove2me | Theorems.hex_4e.hex_c6.Thm_AxiomaticProportionality_corollary_5_pjr_plus_swaps_refines_ejr_plus
-- name    : AxiomaticProportionality.corollary_5_pjr_plus_swaps_refines_ejr_plus
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:36:49.356019+00:00
-- url     : https://prove2.me/theorems/4ec6babc-9b53-55de-925d-0a81728539e1
-- title:
--   Corollary 5 — refinements of PJR+ with independence of approval swaps refine EJR+
-- statement:
--   If $f\subseteq\mathrm{PJR+}$ and $f$ satisfies independence of approval swaps, then $f\subseteq\mathrm{EJR+}$.
--
--   Differences from the source:
--   - encoding: instances I = (N, A, C, k) with N = [n] (n ∈ ℕ⁺), a finite candidate set C, ballots A_i ⊆ C, k ∈ ℕ⁺ and m ≥ k; restrictions I|C′ for |C′| ≥ k → Instance with voters Fin n (0 < n), candidates a Finset ℕ, A i ⊆ C, 0 < k ≤ |C|; a ProportionalityNotion bundles f(I) ⊆ (C choose k); I.restrict C′ h takes the proof h : k ≤ |C′| as a quantified hypothesis; reason: every finite candidate set is in bijection with a finite set of naturals and every renaming is expressible, so the instance class is the same up to relabelling; the size proof always exists where it is quantified
--   - encoding: rational thresholds |N′| ≥ ℓn/k, |N′| ≥ |T|n/k, |N′| > ℓn/(k+1) → ℓ·n ≤ k·|N′|, |T|·n ≤ k·|N′|, ℓ·n < (k+1)·|N′| in ℕ; reason: k > 0, so cross-multiplication is an equivalence
-- source:
--   Dong, Peters, An Axiomatic Analysis of Proportionality Notions in Approval-Based Multiwinner Voting, arXiv:2605.04612v1, Corollary 5, printed p. 12 (PDF p. 13)

import Mathlib
import Definitions.hex_a6.hex_c0.Def_AxiomaticProportionality_Axioms
import Definitions.hex_de.hex_f9.Def_AxiomaticProportionality_JRNotions

namespace AxiomaticProportionality

/-- **Corollary 5** (arXiv:2605.04612v1, printed p. 12, PDF p. 13). If `f ⊆ PJR+` and `f` satisfies
independence of approval swaps, then `f ⊆ EJR+`. -/
theorem corollary_5_pjr_plus_swaps_refines_ejr_plus (f : ProportionalityNotion)
    (hf : Refines f PJRPlus) (hs : IndependenceOfApprovalSwaps f) : Refines f EJRPlus := by sorry

end AxiomaticProportionality
