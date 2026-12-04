-- Prove2me | Theorems.hex_ce.hex_93.Thm_Formalism_L2_SG_Pf_Carrier_JointQuot_integral_eq_of_quot
-- name    : Formalism.L2.SG.Pf.Carrier.JointQuot.integral_eq_of_quot
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T20:18:39.541151+00:00
-- url     : https://prove2.me/theorems/ce93adb5-099c-5105-a106-d6edf065f885
-- title:
--   Joint Quot: integral eq of quot
-- statement:
--   The Joint Quot construction uses the integral eq of quot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CarrierJointQuot.lean#L73-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CarrierJointQuot.lean#L73-L106

import Mathlib
import Definitions.hex_10.hex_e5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierJointPf
import Definitions.hex_6b.hex_47.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RankOneTensors
import Definitions.hex_1e.hex_e7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierJointQuot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Carrier Formalism.L2.SG.Pf.Carrier.JointQuot
open Formalism.L2.SG.RealObj Formalism.L2.SG.Pf.Carrier Formalism.L2.SG.Pf.Carrier.JointPf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {X : Formalism.L2.SG.HidaSetting.HidaSetting D}

theorem Formalism.L2.SG.Pf.Carrier.JointQuot.integral_eq_of_quot (μR ν₁ ν₂ : Measure X.B.I.Ginf) (S : Set X.B.I.Ginf) (hS0 : μR Sᶜ = 0)
    (b : X.B.I.Ginf → ℝ≥0∞) (hbm : Measurable b) (hb1 : ∀ x, ∫⁻ s, b (s * x) ∂μR = 1)
    (h₁ : Formalism.L2.SG.HidaSetting.IsQuotMeasS X.B.I μR ν₁) (h₂ : Formalism.L2.SG.HidaSetting.IsQuotMeasS X.B.I μR ν₂)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (F : X.B.I.Ginf → E) (hF : Continuous F) (hinv : ∀ s ∈ S, ∀ x, F (s * x) = F x) :
    ∫ x, F x ∂ν₁ = ∫ x, F x ∂ν₂ := by sorry
