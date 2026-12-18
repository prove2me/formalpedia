-- Prove2me | Theorems.hex_87.hex_24.Thm_SellSuppInfo_proposition_1
-- name    : SellSuppInfo.proposition_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:30:36.353567+00:00
-- url     : https://prove2.me/theorems/872481e7-b824-5871-9aad-05e6386d40af
-- title:
--   Proposition 1 — optimal two-type menu: high type efficient, IRL binds, ICH binds without full extraction
-- statement:
--   Let $\mathcal T=\{\pi_L,\pi_H\}$ with $U(\pi_H)<U(\pi_L)<\bar U$ and $\rho_H\in(0,1)$. Every optimal menu $(\sigma_L,t_L),(\sigma_H,t_H)$ of (P) satisfies:
--   (a) $U(\sigma_H\vee\pi_H)=\bar U$ (the high type always takes the optimal action);
--   (b) (IRL) binds: $V_L(\sigma_L)-t_L=0$;
--   (c) if full surplus extraction on $\{\pi_L,\pi_H\}$ is not possible, (ICH) binds: $V_H(\sigma_H)-t_H=V_H(\sigma_L)-t_L$.
--
--   Differences from the source:
--   - encoding: signals as finite partitions of Ω × [0,1] into (Lebesgue) measurable messages; U(π) = Σ µ(s) u(s) with posteriors µ(ω|s) → Signal: Finset of nonempty sets with Borel-measurable sections partitioning Ω × unitInterval; U(π) = Σ_s max_a Σ_ω µ0(ω) µ(s|ω) u(a,ω), the join value (7) summed over all pairs; reason: Lean convention; µ(s)·u(s) equals the unnormalized max for µ(s) > 0, null messages and null intersections contribute 0 as in (4) and (7); a Lebesgue-measurable message agrees with a Borel one up to a null set and every value depends on messages only through the measures of their sections, so restricting to Borel messages changes no value; same instances
--   - reading: The optimal menu (σL, tL), (σH, tH) is such that → every optimal menu of (P) satisfies (a)–(c); existence is not asserted; reason: the paper does not claim uniqueness; existence follows from Theorem 2(i)
-- source:
--   Skënderaj, Selling Supplemental Information, arXiv:2511.14103v3, Proposition 1, p. 22

import Mathlib
import Definitions.hex_58.hex_83.Def_SellSuppInfo_Model
import Definitions.hex_b7.hex_40.Def_SellSuppInfo_Screening
import Definitions.hex_38.hex_55.Def_SellSuppInfo_TwoType

namespace SellSuppInfo

/-- **Proposition 1** (Skënderaj, Selling Supplemental Information, arXiv:2511.14103v3,
Proposition 1, p. 22). Let `T = {πL, πH}` with `U(πH) < U(πL) < Ū` and `ρH ∈ (0,1)`. Every
optimal menu `(σL, tL), (σH, tH)` of (P) satisfies:
(a) the high type always takes the optimal action, `U(σH ∨ πH) = Ū`;
(b) (IRL) binds, `V_L(σL) − tL = 0`;
(c) if full surplus extraction on `{πL, πH}` is not possible, then (ICH) binds,
`V_H(σH) − tH = V_H(σL) − tL`.

**Formalization Note.** "The optimal menu" is read as every optimal menu; existence is not
asserted here (Theorem 2(i) gives it). -/
theorem proposition_1 {Ω A : Type*} [Fintype Ω] [Fintype A] (D : DecisionProblem Ω A)
    (πL πH : Signal Ω) (hHL : U D πH < U D πL) (hL : U D πL < Ubar D)
    (ρH : ℝ) (hρ0 : 0 < ρH) (hρ1 : ρH < 1) (m : Menu2 Ω)
    (hm : IsOptimalMenu D πL πH ρH m) :
    Ujoin D m.σH πH = Ubar D ∧
      V D m.σL πL - m.tL = 0 ∧
      (¬ FullSurplusExtraction D {πL, πH} → V D m.σH πH - m.tH = V D m.σL πH - m.tL) := by sorry

end SellSuppInfo
