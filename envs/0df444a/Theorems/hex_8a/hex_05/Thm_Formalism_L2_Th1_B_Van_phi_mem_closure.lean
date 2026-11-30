-- Prove2me | Theorems.hex_8a.hex_05.Thm_Formalism_L2_Th1_B_Van_phi_mem_closure
-- name    : Formalism.L2.Th1.B.Van.phi_mem_closure
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:26:17.746841+00:00
-- url     : https://prove2.me/theorems/8a054274-bf6b-5933-ad15-fb4c6257a1b4
-- title:
--   Van: phi mem closure
-- statement:
--   The Van construction uses the phi mem closure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/FrobeniusFibreCurves/LogarithmicSubstitution/TwoAdicScalarConditions.lean#L53-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/FrobeniusFibreCurves/LogarithmicSubstitution/TwoAdicScalarConditions.lean#L53-L58

import Definitions.hex_df.hex_89.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_FinalD
import Definitions.hex_ad.hex_88.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_BiextensionFormalMulMul
import Definitions.hex_65.hex_2e.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_CurveJetsUnitBall
import Definitions.hex_e0.hex_82.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_StatementE
import Definitions.hex_9e.hex_04.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_StatementI
import Definitions.hex_c2.hex_a8.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_TwoAdicScalarConditions
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.B Formalism.L2.Th1.B.Van
open Formalism.DworkPowerSeriesWeights (Integral)
open Formalism.InvariantFactorPaths.G7 (Simeq at1 cob d1 swap2 DivAB)
open Formalism.G (unitBall)
open Formalism.L2.Th1.C (IsLogPair mulBy EndInt PhNormAt IsBinomScalar FGInt LG)
variable {K : Type} [NormedField K] [NormedAlgebra ℚ_[2] K]

theorem Formalism.L2.Th1.B.Van.phi_mem_closure (x : ℤ_[2]) : phi K x ∈ closure (Set.range (fun n : ℤ => (n : K))) := by sorry
