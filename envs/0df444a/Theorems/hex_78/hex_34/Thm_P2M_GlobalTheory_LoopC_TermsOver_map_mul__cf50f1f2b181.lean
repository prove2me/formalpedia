-- Prove2me | Theorems.hex_78.hex_34.Thm_P2M_GlobalTheory_LoopC_TermsOver_map_mul__cf50f1f2b181
-- name    : P2M_GlobalTheory_LoopC_TermsOver_map_mul__cf50f1f2b181
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T23:03:25.502298+00:00
-- url     : https://prove2.me/theorems/7834a821-eb84-5243-ac06-e4c7915aac51
-- title:
--   P2 M Global Theory Loop C Terms Over map mul  cf50f1f2b181: P2 M Global Theory Loop C Terms Over map mul  cf50f1f2b181
-- statement:
--   The P2 M Global Theory Loop C Terms Over map mul  cf50f1f2b181 construction uses the P2 M Global Theory Loop C Terms Over map mul  cf50f1f2b181 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CountTermsGramClassOverSublattice.lean#L60-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CountTermsGramClassOverSublattice.lean#L60-L62

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_3f.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StandardBaseFlagComplementIntegralLatticeStatement
import Definitions.hex_47.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DefiniteLatticeDiscriminantModuleCardDetSqStatement
import Definitions.hex_00.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameTermCountSublatticeBoundStatement
import Definitions.hex_40.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsGramRepresentativeSizeLeHHSqStatement
import Definitions.hex_f9.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CountTermsGramClassOverSublattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.TermsOver
variable {E : Type} [Field E] {n : ℕ}

theorem P2M_GlobalTheory_LoopC_TermsOver_map_mul__cf50f1f2b181 (A B : Matrix (Fin n) (Fin n) (𝓞 E)) :
    (A * B).map (fun x => (x : E)) = A.map (fun x => (x : E)) * B.map (fun x => (x : E)) := by sorry

alias «GlobalTheory».«LoopC».«TermsOver».«map_mul'» := P2M_GlobalTheory_LoopC_TermsOver_map_mul__cf50f1f2b181
