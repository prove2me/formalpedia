-- Prove2me | Theorems.hex_c1.hex_58.Thm_P2M_GlobalTheory_HL_TermPhase_hf_zero_left__9f98ddc22a3f
-- name    : P2M_GlobalTheory_HL_TermPhase_hf_zero_left__9f98ddc22a3f
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:46:23.158478+00:00
-- url     : https://prove2.me/theorems/c158073d-fa92-59a5-9064-d9eafc3ba730
-- title:
--   P2 M Global Theory HL Term Phase hf zero left  9f98ddc22a3f: P2 M Global Theory HL Term Phase hf zero left  9f98ddc22a3f
-- statement:
--   The P2 M Global Theory HL Term Phase hf zero left  9f98ddc22a3f construction uses the P2 M Global Theory HL Term Phase hf zero left  9f98ddc22a3f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LocalTermWeightEqCharacterMulInv.lean#L111-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LocalTermWeightEqCharacterMulInv.lean#L111-L114

import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_53.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_VolPin
import Definitions.hex_3d.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_Vanish
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_0f.hex_24.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PlacesOf
import Definitions.hex_36.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalTermWeightEqCharacterMulInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.HL GlobalTheory.LocOver
open scoped Pointwise ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.HL GlobalTheory.HL.TermPhase

theorem P2M_GlobalTheory_HL_TermPhase_hf_zero_left__9f98ddc22a3f {F E : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [CommRing E] [Algebra F E]
    [TopologicalSpace E] (L : Loc.LocE F E) {n : ℕ} (Hm : Matrix (Fin n) (Fin n) E) (y : Fin n → E) :
    hf L Hm 0 y = 0 := by sorry

alias «GlobalTheory».«HL».«TermPhase».«hf_zero_left'» := P2M_GlobalTheory_HL_TermPhase_hf_zero_left__9f98ddc22a3f
