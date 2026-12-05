-- Prove2me | Theorems.hex_8b.hex_fd.Thm_P2M_GlobalTheory_KeyRel_map_mul__86d9741dc8fe
-- name    : P2M_GlobalTheory_KeyRel_map_mul__86d9741dc8fe
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:47:14.321619+00:00
-- url     : https://prove2.me/theorems/8bfd8858-2cdf-568f-8315-00aff16cfd76
-- title:
--   P2 M Global Theory Key Rel map mul  86d9741dc8fe: P2 M Global Theory Key Rel map mul  86d9741dc8fe
-- statement:
--   The P2 M Global Theory Key Rel map mul  86d9741dc8fe construction uses the P2 M Global Theory Key Rel map mul  86d9741dc8fe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SameRowDoubleCosetInnerDataOneRationalClass.lean#L278-L281
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SameRowDoubleCosetInnerDataOneRationalClass.lean#L278-L281

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_b6.hex_47.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniqueIsometryFixingBothFramesOfFrameAdaptStatement
import Definitions.hex_1e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermRowDoubleCosetEqIffIsometriesStatement
import Definitions.hex_5d.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SameRowDoubleCosetInnerDataOneRationalClass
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

theorem P2M_GlobalTheory_KeyRel_map_mul__86d9741dc8fe (a b : GV D) (A : Submodule D.host.E (VS D).V) :
    A.map ((a * b : GV D) : (VS D).V →ₗ[D.host.E] (VS D).V) =
      (A.map (b : (VS D).V →ₗ[D.host.E] (VS D).V)).map (a : (VS D).V →ₗ[D.host.E] (VS D).V) := by sorry

alias «GlobalTheory».«KeyRel».«map_mul'» := P2M_GlobalTheory_KeyRel_map_mul__86d9741dc8fe
