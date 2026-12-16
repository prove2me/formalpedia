-- Prove2me | Theorems.hex_9e.hex_ab.Thm_GlobalTheory_QResChar_trace_redM
-- name    : GlobalTheory.QResChar.trace_redM
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:38:45.019741+00:00
-- url     : https://prove2.me/theorems/9eab463d-c5a1-5335-9b03-8b90d3aae164
-- title:
--   QRes Char: trace red M
-- statement:
--   The QRes Char construction uses the trace red M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniformizerSectionAtPrimeSet.lean#L242-L254
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniformizerSectionAtPrimeSet.lean#L242-L254

import Mathlib
import Definitions.hex_df.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NabBaseChange
import Definitions.hex_18.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemCompletedPairLatticeIffAdjointFrameMatrixInte
import Definitions.hex_24.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemCompletedPairLatticeIffFrameMatrixIntegralOnH
import Definitions.hex_e4.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsDualHalfLatticeDetectingCharacter
import Definitions.hex_c1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemHatIffOfSelfDual
import Definitions.hex_c6.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinPartMulIncAMem
import Definitions.hex_8d.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_InfPartOfSplitIdem
import Definitions.hex_d5.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniformizerSectionAtPrimeSet
import Theorems.hex_ea.hex_4f.Thm_Formalism_FourierDecayAlt_P_B2x5_lift_add
import Theorems.hex_ee.hex_41.Thm_Formalism_FourierDecayAlt_P_B2x5_lift_zero
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_84.hex_8d.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_Lat_eq_lift_of_infPart
import Theorems.hex_75.hex_32.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_Lat_toEAf_liftE
import Theorems.hex_8b.hex_0d.Thm_Formalism_L2_Th1_A_CubeR_lift
import Theorems.hex_bd.hex_93.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hA
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_fa.hex_fc.Thm_GlobalTheory_GLq_LabelModel_lift
import Theorems.hex_fd.hex_09.Thm_GlobalTheory_GalOfCusp_IsConjDual_trace
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_2b.hex_19.Thm_GlobalTheory_SignedHC_InCoset_lift
import Theorems.hex_cb.hex_a5.Thm_GlobalTheory_SplitDualElt_lift_add
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_78.hex_c8.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_lift_zero
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR
open Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open GlobalTheory.ConjTwist GlobalTheory.ExportSeries GlobalTheory.SeriesTie GlobalTheory.OnTies GlobalTheory.OnCmp GlobalTheory.BaseCmp
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Classical
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000
noncomputable section
open GlobalTheory GlobalTheory.QResChar
open Formalism.IndefR.Fin.LevelGroupLemmas.Lat (liftE lift lift_add lift_zero toEAf_liftE eq_lift_of_infPart)

theorem GlobalTheory.QResChar.trace_redM {D : D7} (PP : Pl D.host.E) {a b : ℕ} {A : Matrix (Fin a) (Fin b) (EAf D)} {B : Matrix (Fin b) (Fin a) (EAf D)}
    (hA : IsIntM A) (hB : IsIntM B) :
    ∃ h : Matrix.trace (A * B) ∈ Formalism.L2.Herm.intAf D.host.F D.host.E,
      Matrix.trace (redM PP A * redM PP B) = resS D.host.F PP ⟨_, h⟩ := by sorry
