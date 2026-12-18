-- Prove2me | Theorems.hex_65.hex_54.Thm_SellSuppInfo_corollary_1
-- name    : SellSuppInfo.corollary_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:30:13.075361+00:00
-- url     : https://prove2.me/theorems/6554d252-f2d8-5759-9e24-a24c9dab1d11
-- title:
--   Corollary 1 — with two actions, full surplus extraction on every finite type space
-- statement:
--   If $|A|=2$, the data broker can extract the full surplus (Definition 1) for every finite type space $\mathcal T\subset\Pi$.
--
--   Differences from the source:
--   - encoding: signals as finite partitions of Ω × [0,1] into (Lebesgue) measurable messages; U(π) = Σ µ(s) u(s) with posteriors µ(ω|s) → Signal: Finset of nonempty sets with Borel-measurable sections partitioning Ω × unitInterval; U(π) = Σ_s max_a Σ_ω µ0(ω) µ(s|ω) u(a,ω), the join value (7) summed over all pairs; reason: Lean convention; µ(s)·u(s) equals the unnormalized max for µ(s) > 0, null messages and null intersections contribute 0 as in (4) and (7); a Lebesgue-measurable message agrees with a Borel one up to a null set and every value depends on messages only through the measures of their sections, so restricting to Borel messages changes no value; same instances
-- source:
--   Skënderaj, Selling Supplemental Information, arXiv:2511.14103v3, Corollary 1, p. 18

import Mathlib
import Definitions.hex_58.hex_83.Def_SellSuppInfo_Model
import Definitions.hex_b7.hex_40.Def_SellSuppInfo_Screening

namespace SellSuppInfo

/-- **Corollary 1** (Skënderaj, Selling Supplemental Information, arXiv:2511.14103v3,
Corollary 1, p. 18). If `|A| = 2`, the data broker can extract the full surplus
(Definition 1) for every finite type space `T ⊂ Π`. -/
theorem corollary_1 {Ω A : Type*} [Fintype Ω] [Fintype A] (D : DecisionProblem Ω A)
    (hA : Fintype.card A = 2) :
    ∀ T : Set (Signal Ω), T.Finite → FullSurplusExtraction D T := by sorry

end SellSuppInfo
