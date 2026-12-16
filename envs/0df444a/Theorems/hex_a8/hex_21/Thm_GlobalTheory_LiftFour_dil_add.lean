-- Prove2me | Theorems.hex_a8.hex_21.Thm_GlobalTheory_LiftFour_dil_add
-- name    : GlobalTheory.LiftFour.dil_add
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T04:15:50.112076+00:00
-- url     : https://prove2.me/theorems/a82196f4-64e2-5ea6-821c-12eb8b58f6b0
-- title:
--   Lift Four: dil add
-- statement:
--   The Lift Four construction uses the dil add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LiftDatumConjugateHalfFiniteFourierSum.lean#L22-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LiftDatumConjugateHalfFiniteFourierSum.lean#L22-L24

import Mathlib
import Definitions.hex_df.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NabBaseChange
import Definitions.hex_d3.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniformizerSectionAtPrimeSetStatement
import Definitions.hex_8a.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHalfDilatedReductionResidueMatricesStatement
import Definitions.hex_28.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLatticeIffUniformiserReductionVanishesStatement
import Definitions.hex_eb.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemCompletedPairLatticeIffAdjointFrameMatrixInteStatement
import Definitions.hex_f2.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemCompletedPairLatticeIffFrameMatrixIntegralOnHStatement
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompletedPairLatticeDilationMemOfIntegerStatement
import Definitions.hex_a8.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResidueMatrixDatumFourierExpansionGaussSumStatement
import Definitions.hex_9b.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitAwayFromLevelProdNormalisedMatrixGaussSumStatement
import Definitions.hex_12.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftDatumConjugateHalfFiniteFourierSum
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR
open Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open GlobalTheory.ConjTwist GlobalTheory.ExportSeries GlobalTheory.SeriesTie GlobalTheory.OnTies GlobalTheory.OnCmp GlobalTheory.BaseCmp
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Classical
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000
open GlobalTheory GlobalTheory.LiftFour

theorem GlobalTheory.LiftFour.dil_add {D : D7} (i : Fin D.R.m) (a : D.host.E) (x y : WO (Vc D i) (Wc D i)) :
    dil i a (x + y) = dil i a x + dil i a y := by sorry
