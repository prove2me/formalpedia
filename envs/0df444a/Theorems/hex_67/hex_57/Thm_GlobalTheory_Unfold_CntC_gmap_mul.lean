-- Prove2me | Theorems.hex_67.hex_57.Thm_GlobalTheory_Unfold_CntC_gmap_mul
-- name    : GlobalTheory.Unfold.CntC.gmap_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:22:34.097128+00:00
-- url     : https://prove2.me/theorems/67578ee0-6cdc-5365-a31c-b2c4f448f487
-- title:
--   Cnt C: gmap mul
-- statement:
--   The Cnt C construction uses the gmap mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TermsSameRationalInnerClassAreTranslates.lean#L23-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TermsSameRationalInnerClassAreTranslates.lean#L23-L31

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_57.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameAdaptedIsometryMapFlagSpacesStatement
import Definitions.hex_41.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalUnipotentFrameAdaptedAndInvMemStatement
import Definitions.hex_76.hex_47.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowLatticesEqOfAdaptedIsometryInnerLatticesEqStatement
import Definitions.hex_26.hex_61.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InnerLatticeIdentificationCompatOfGraphEqStatement
import Definitions.hex_37.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentRightChangeMovesFlagComplementStatement
import Definitions.hex_13.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermsSameRationalInnerClassAreTranslates
import Theorems.hex_23.hex_b5.Thm_GlobalTheory_Unfold_SideEq_gmap_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
open GlobalTheory GlobalTheory.Unfold GlobalTheory.Unfold.CntC
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem GlobalTheory.Unfold.CntC.gmap_mul (a b : GV D) (M : LV D) :
    Formalism.HermitianLatticesTheory.gmap (a * b) M = Formalism.HermitianLatticesTheory.gmap a (Formalism.HermitianLatticesTheory.gmap b M) := by sorry
