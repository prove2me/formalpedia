-- Prove2me | Theorems.hex_aa.hex_25.Thm_SellSuppInfo_corollary_2
-- name    : SellSuppInfo.corollary_2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:31:29.097902+00:00
-- url     : https://prove2.me/theorems/aa252d39-d395-52fe-9eb8-13607811bf75
-- title:
--   Corollary 2 — excluding the low type is suboptimal for every ρH iff f′(0+) = 1
-- statement:
--   Let $\mathcal T=\{\pi_L,\pi_H\}$ with $U(\pi_H)<U(\pi_L)<\bar U$. Excluding the low type is suboptimal for every $\rho_H\in(0,1)$ (no optimal menu gives her a signal with $V_L(\sigma_L)=0$) if and only if $f'(0+)=1$.
--
--   Differences from the source:
--   - encoding: signals as finite partitions of Ω × [0,1] into (Lebesgue) measurable messages; U(π) = Σ µ(s) u(s) with posteriors µ(ω|s) → Signal: Finset of nonempty sets with Borel-measurable sections partitioning Ω × unitInterval; U(π) = Σ_s max_a Σ_ω µ0(ω) µ(s|ω) u(a,ω), the join value (7) summed over all pairs; reason: Lean convention; µ(s)·u(s) equals the unnormalized max for µ(s) > 0, null messages and null intersections contribute 0 as in (4) and (7); a Lebesgue-measurable message agrees with a Borel one up to a null set and every value depends on messages only through the measures of their sections, so restricting to Borel messages changes no value; same instances
--   - reading: excluding the low type is suboptimal → no optimal menu has V(σL | πL) = 0; reason: negation of 'excluding the low type is optimal' as read in Theorem 2(ii)
--   - encoding: f′(0+) → fRightDeriv0, identified with the right limit by Theorem 2(ii); reason: explicit right derivative; avoids derivWithin's junk value
-- source:
--   Skënderaj, Selling Supplemental Information, arXiv:2511.14103v3, Corollary 2, p. 24

import Mathlib
import Definitions.hex_58.hex_83.Def_SellSuppInfo_Model
import Definitions.hex_38.hex_55.Def_SellSuppInfo_TwoType

namespace SellSuppInfo

/-- **Corollary 2** (Skënderaj, Selling Supplemental Information, arXiv:2511.14103v3,
Corollary 2, p. 24). Let `T = {πL, πH}` with `U(πH) < U(πL) < Ū`. Excluding the low type is
suboptimal for every `ρH ∈ (0,1)` (no optimal menu gives her a signal with `V_L(σL) = 0`) if and
only if `f′(0+) = 1`.

**Formalization Note.** `f′(0+)` is `fRightDeriv0`, the infimum of `(f(z) − f(0))/z` over
`z ∈ (0, V̄_L]`, which Theorem 2(ii) identifies with the right limit; `f` does not depend on
`ρH`. -/
theorem corollary_2 {Ω A : Type*} [Fintype Ω] [Fintype A] (D : DecisionProblem Ω A)
    (πL πH : Signal Ω) (hHL : U D πH < U D πL) (hL : U D πL < Ubar D) :
    (∀ ρH : ℝ, 0 < ρH → ρH < 1 → ¬ ExclusionOptimal D πL πH ρH) ↔
      fRightDeriv0 D πL πH = 1 := by sorry

end SellSuppInfo
