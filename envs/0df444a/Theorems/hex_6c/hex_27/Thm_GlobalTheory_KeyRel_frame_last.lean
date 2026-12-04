-- Prove2me | Theorems.hex_6c.hex_27.Thm_GlobalTheory_KeyRel_frame_last
-- name    : GlobalTheory.KeyRel.frame_last
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T03:30:27.077475+00:00
-- url     : https://prove2.me/theorems/6c2751a5-7a9c-5afd-876e-0517cd166a21
-- title:
--   Key Rel: frame last
-- statement:
--   The Key Rel construction uses the frame last property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SameRowDoubleCosetInnerDataOneRationalClass.lean#L39-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SameRowDoubleCosetInnerDataOneRationalClass.lean#L39-L41

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_b6.hex_47.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniqueIsometryFixingBothFramesOfFrameAdaptStatement
import Definitions.hex_1e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermRowDoubleCosetEqIffIsometriesStatement
import Definitions.hex_5d.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SameRowDoubleCosetInnerDataOneRationalClass
import Theorems.hex_c5.hex_77.Thm_PI_TCS_frame_last
import Theorems.hex_e6.hex_bb.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_frame_last
import Theorems.hex_71.hex_d9.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_EigB_frame_last

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.KeyRel
variable {D : D7}

theorem GlobalTheory.KeyRel.frame_last {T : D.host.E} (P : LFlag (VS D) D.R.rS T) : frame P (Fin.last D.R.rS) = P.fl.z := by sorry
