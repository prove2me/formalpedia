-- Prove2me | Theorems.hex_8a.hex_f4.Thm_HodgeComputer_FourPlusTwoResidual_exists_ratio_chart_normalizations_in_delta_frame
-- name    : HodgeComputer.FourPlusTwoResidual.exists_ratio_chart_normalizations_in_delta_frame
-- status  : Open
-- author  : @pageman
-- created : 2026-11-28T10:22:14.549027+00:00
-- url     : https://prove2.me/theorems/8af475f8-e981-4727-a7a4-2ca477175415
-- title:
--   Ratio-chart derivation normalizations in a delta-frame
-- statement:
--   **Claim.** In a $\delta$-frame compatible with core ratio coordinates, the chart derivations satisfy the `RatioChartT4Witness` normalizations on $a,s,t$.
--
--   Prefer standard ratio coordinates $a=\iota(x_0)$, $t=\iota(y_0)/a$, $s=\iota(y_1)/\iota(y_0)$ with $\delta_i$ extending $\partial_i$.

import Definitions.hex_76.hex_da.Def_HodgeComputerFourPlusTwoRatioChartFrame
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Derivation.Basic

set_option autoImplicit false
noncomputable section

theorem HodgeComputer.FourPlusTwoResidual.exists_ratio_chart_normalizations_in_delta_frame
    {K : Type} [Field K] [CharZero K]
    [Algebra (MvPolynomial (Fin 4) ℂ) K]
    [IsFractionRing (MvPolynomial (Fin 4) ℂ) K]
    (δ : Fin 4 → Derivation ℤ K K)
    (Dr Ds Dt : Derivation ℤ K K)
    (a s t P : K)
    (ha : a ≠ 0) (ht : t ≠ 0)
    (hP : a ^ 6 * P = algebraMap (MvPolynomial (Fin 4) ℂ) K HodgeComputer.FourPlusTwoResidual.core)
    (hSrc : a ^ 6 * t ^ 3 = algebraMap (MvPolynomial (Fin 4) ℂ) K HodgeComputer.FourPlusTwoResidual.coreSource)
    (hFrame : HodgeComputer.FourPlusTwoResidual.RatioChartDeltaFrame δ Dr Ds Dt a s t) :
    Dr a = 0 ∧ Ds a = 0 ∧ Dt a = 0 ∧
      Dr t = 0 ∧ Ds t = 0 ∧ Dt t = 1 ∧
        Ds s = 1 := by sorry
