-- Prove2me | Theorems.hex_c6.hex_8e.Thm_PositivityTheory_Tls2_Ming3_LawX_integral_om
-- name    : PositivityTheory.Tls2.Ming3.LawX.integral_om
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T15:01:37.714742+00:00
-- url     : https://prove2.me/theorems/c68e8558-2b29-5102-a92f-4ab3f5bda0ce
-- title:
--   Law X: integral om
-- statement:
--   The Law X construction uses the integral om property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/GermIntegrals/RealPowerProductEqOne.lean#L34-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/GermIntegrals/RealPowerProductEqOne.lean#L34-L49

import Definitions.hex_32.hex_e4.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_GermIntegrals_StepSt
import Definitions.hex_85.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaPairDetTwist
import Definitions.hex_06.hex_15.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_GermIntegrals_RealPowerProductEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThetaGL ValuativeRel PositivityTheory.Tls2.Ming3
open PositivityTheory PositivityTheory.Tls2 PositivityTheory.Tls2.Ming3 PositivityTheory.Tls2.Ming3.LawX
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable [MeasurableSpace k] [BorelSpace k]

theorem PositivityTheory.Tls2.Ming3.LawX.integral_om (hcov : CovSt) (ν : Measure k) (hν : IsUnitVol ν) {r N : ℕ} (μ : kˣ →* ℂˣ)
    (g : GL (Fin r) k) (h : GL (Fin N) k) (Φ : Matrix (Fin N) (Fin r) k → ℂ) :
    ∫ x, om μ g h Φ x ∂volM ν (Fin N) (Fin r) =
      (μ (Matrix.GeneralLinearGroup.det g) : ℂ) * ((μ (Matrix.GeneralLinearGroup.det h))⁻¹ : ℂˣ) *
        ((nabs k (Matrix.GeneralLinearGroup.det g) ^ (-(N : ℝ) / 2) : ℝ) : ℂ) *
        ((nabs k (Matrix.GeneralLinearGroup.det h) ^ ((r : ℝ) / 2) : ℝ) : ℂ) *
        ∫ x, Φ x ∂volM ν (Fin N) (Fin r) := by sorry
