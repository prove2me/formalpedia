-- Prove2me | Theorems.hex_a0.hex_3a.Thm_HodgeComputer_FourPlusTwoResidual_ratio_chart_t4_witness_of_source_and_normalizations
-- name    : HodgeComputer.FourPlusTwoResidual.ratio_chart_t4_witness_of_source_and_normalizations
-- status  : Proved
-- author  : @pageman
-- created : 2026-11-28T09:48:16.297966+00:00
-- url     : https://prove2.me/theorems/a03aa8bc-7125-4776-8f84-034dcaacd8bc
-- title:
--   Assemble RatioChartT4Witness from source + normalizations
-- statement:
--   **Claim.** Bundle normalizations + `RatioChartSourceT4` into `RatioChartT4Witness` (definitional).

import Definitions.hex_04.hex_09.Def_HodgeComputerFourPlusTwoWormholeBridge
import Mathlib.RingTheory.Derivation.Basic

set_option autoImplicit false
noncomputable section

theorem HodgeComputer.FourPlusTwoResidual.ratio_chart_t4_witness_of_source_and_normalizations
    {K : Type} [Field K] [CharZero K]
    (Dr Ds Dt : Derivation ℤ K K) (a s t P qr qs qt : K)
    (ha : a ≠ 0) (ht : t ≠ 0)
    (hDa : Dr a = 0) (hDsa : Ds a = 0) (hDta : Dt a = 0)
    (hDt : Dr t = 0) (hDst : Ds t = 0) (hDtt : Dt t = 1)
    (hDss : Ds s = 1)
    (hSrc : HodgeComputer.FourPlusTwoResidual.RatioChartSourceT4 Dr Ds Dt P qr qs qt t) :
    HodgeComputer.FourPlusTwoResidual.RatioChartT4Witness Dr Ds Dt a s t P qr qs qt := by sorry
