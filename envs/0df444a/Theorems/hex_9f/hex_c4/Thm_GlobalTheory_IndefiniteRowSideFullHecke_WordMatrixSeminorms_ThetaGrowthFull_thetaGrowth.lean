-- Prove2me | Theorems.hex_9f.hex_c4.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowthFull_thetaGrowth
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.WordMatrixSeminorms.ThetaGrowthFull.thetaGrowth
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:31:28.007082+00:00
-- url     : https://prove2.me/theorems/9fc49856-37d2-5c78-a50b-473ad840572d
-- title:
--   Theta Growth Full: theta Growth
-- statement:
--   The Theta Growth Full construction uses the theta Growth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/ThetaAbsoluteSum.lean#L195-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/ThetaAbsoluteSum.lean#L195-L197

import Mathlib
import Definitions.hex_a4.hex_7f.Def_Formalism_LocalToGlobal_IndefiniteReal_OrthogonalComplementCharacterisation
import Definitions.hex_49.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHeightLeTwoMulQuotHeight
import Definitions.hex_c1.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittDecompSymplInclIsotropicInclAnisotropic
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory NumberField
open GlobalTheory.MixModel GlobalTheory.Grow
open scoped TensorProduct NNReal ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.WordMatrixSeminorms
variable {D : D7}

theorem GlobalTheory.IndefiniteRowSideFullHecke.WordMatrixSeminorms.ThetaGrowthFull.thetaGrowth (h : ThetaGrowthFull) : ThetaGrowth := by sorry
