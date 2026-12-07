-- Prove2me | Theorems.hex_d6.hex_61.Thm_P2M_GlobalTheory_LevelCompact_actO_actO__07aa97d587c7
-- name    : P2M_GlobalTheory_LevelCompact_actO_actO__07aa97d587c7
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-07T21:02:58.780494+00:00
-- url     : https://prove2.me/theorems/d6613530-2d50-524a-9e20-e6b49026b751
-- title:
--   P2 M Global Theory Level Compact act O act O  07aa97d587c7: P2 M Global Theory Level Compact act O act O  07aa97d587c7
-- statement:
--   The P2 M Global Theory Level Compact act O act O  07aa97d587c7 construction uses the P2 M Global Theory Level Compact act O act O  07aa97d587c7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsCommonHeisenbergLevelWeilTransformCompact.lean#L29-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsCommonHeisenbergLevelWeilTransformCompact.lean#L29-L33

import Mathlib
import Definitions.hex_7b.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsQuasiFam
import Definitions.hex_fc.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RealSizeNonneg
import Definitions.hex_0e.hex_1e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_UnifModGrowthOfIsUnifModerate
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_3c.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsCommonHeisenbergLevelWeilTransformCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Unf
open scoped ComplexOrder ENNReal NNReal ContDiff
open GlobalTheory GlobalTheory.LevelCompact
variable {D : D7}

theorem P2M_GlobalTheory_LevelCompact_actO_actO__07aa97d587c7 (S T : HSp D) (g g' : GA D S) (h h' : GA D T) (x : WO S T) :
    actO S T g h (actO S T g' h' x) = actO S T (g * g') (h * h') x := by sorry

alias «GlobalTheory».«LevelCompact».«actO_actO'» := P2M_GlobalTheory_LevelCompact_actO_actO__07aa97d587c7
