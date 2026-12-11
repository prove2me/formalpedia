-- Prove2me | Theorems.hex_61.hex_51.Thm_P2M_GlobalTheory_BaseCmp_unitOff_mul__37051c943de0
-- name    : P2M_GlobalTheory_BaseCmp_unitOff_mul__37051c943de0
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T21:47:33.039958+00:00
-- url     : https://prove2.me/theorems/61515377-1583-5e58-a269-22932acb884b
-- title:
--   P2 M Global Theory Base Cmp unit Off mul  37051c943de0: P2 M Global Theory Base Cmp unit Off mul  37051c943de0
-- statement:
--   The P2 M Global Theory Base Cmp unit Off mul  37051c943de0 construction uses the P2 M Global Theory Base Cmp unit Off mul  37051c943de0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CentralUniformiserActsByDilationTameKernel.lean#L25-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CentralUniformiserActsByDilationTameKernel.lean#L25-L34

import Mathlib
import Definitions.hex_df.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NabBaseChange
import Definitions.hex_a1.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeilOperatorIdempotentSumVacuumNormalisedSumStatement
import Definitions.hex_23.hex_97.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_ActsLinOfSplitLin
import Definitions.hex_63.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepApplyEqSmulOfHalfIndicatorBaseStatement
import Definitions.hex_00.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TameKernelTypePlaceThetaVectorLatticeFixedStatement
import Definitions.hex_5b.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScalarDilationElementSupportDetPullbackStatement
import Definitions.hex_b5.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConjHalfCosetRepsScalarDilationStatement
import Definitions.hex_6b.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumHeisenbergTranslatesBaseVectorEqCardSmulStatement
import Definitions.hex_95.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedSplittingCharacterUnitOffPlacesStatement
import Definitions.hex_9d.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralUniformiserActsByDilationTameKernel
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR
open Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open GlobalTheory.ConjTwist GlobalTheory.ExportSeries GlobalTheory.SeriesTie GlobalTheory.OnTies GlobalTheory.OnCmp GlobalTheory.BaseCmp
open Formalism.IndefR.Fin Formalism.IndefR.Fin.LevelGroupLemmas
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.BaseCmp

theorem P2M_GlobalTheory_BaseCmp_unitOff_mul__37051c943de0 {N : ℕ} {u v : ℂ} (hu : GlobalTheory.ConjTwist.UnitOff N u) (hv : GlobalTheory.ConjTwist.UnitOff N v) :
    GlobalTheory.ConjTwist.UnitOff N (u * v) := by sorry

alias «GlobalTheory».«BaseCmp».«unitOff_mul'» := P2M_GlobalTheory_BaseCmp_unitOff_mul__37051c943de0
