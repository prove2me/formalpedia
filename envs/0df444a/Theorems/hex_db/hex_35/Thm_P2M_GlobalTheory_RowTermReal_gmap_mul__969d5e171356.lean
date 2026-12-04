-- Prove2me | Theorems.hex_db.hex_35.Thm_P2M_GlobalTheory_RowTermReal_gmap_mul__969d5e171356
-- name    : P2M_GlobalTheory_RowTermReal_gmap_mul__969d5e171356
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T14:56:48.865617+00:00
-- url     : https://prove2.me/theorems/db351dbd-8b0f-5bc7-ad9c-9c389d184ee8
-- title:
--   P2 M Global Theory Row Term Real gmap mul  969d5e171356: P2 M Global Theory Row Term Real gmap mul  969d5e171356
-- statement:
--   The P2 M Global Theory Row Term Real gmap mul  969d5e171356 construction uses the P2 M Global Theory Row Term Real gmap mul  969d5e171356 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsRowTermOfLocalCompletionsTerms.lean#L23-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsRowTermOfLocalCompletionsTerms.lean#L23-L25

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_a8.hex_f2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NilradicalLatticeZMemSpan
import Definitions.hex_5b.hex_7c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGramActRRep
import Definitions.hex_38.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GluedTermFrameAdmissibleIntegralStatement
import Definitions.hex_09.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowLatticeOfLocallyStandardFrameStatement
import Definitions.hex_95.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowRepresentativesUpToFrameAdaptedIsometryStatement
import Definitions.hex_65.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsRowTermOfLocalCompletionsTerms
import Theorems.hex_df.hex_59.Thm_P2M_PI_DCRelEquiv_UnitaryGroupMassFormula_gmap_mul__68e6ad09550b
import Theorems.hex_a2.hex_b9.Thm_P2M_PI_UnitaryGroupMassFormula_BetaModX_gmap_mul__e9fd65a91f33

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
open GlobalTheory GlobalTheory.RowTermReal
variable {D : D7}

theorem P2M_GlobalTheory_RowTermReal_gmap_mul__969d5e171356 (a b : GV D) (L : LV D) :
    Formalism.HermitianLatticesTheory.gmap (a * b) L = Formalism.HermitianLatticesTheory.gmap a (Formalism.HermitianLatticesTheory.gmap b L) := by sorry

alias «GlobalTheory».«RowTermReal».«gmap_mul'» := P2M_GlobalTheory_RowTermReal_gmap_mul__969d5e171356
