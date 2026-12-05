-- Prove2me | Theorems.hex_55.hex_f2.Thm_P2M_GlobalTheory_HL_TermPhase_hf_smul_left__0ae23e27fd7e
-- name    : P2M_GlobalTheory_HL_TermPhase_hf_smul_left__0ae23e27fd7e
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:46:43.321633+00:00
-- url     : https://prove2.me/theorems/55f2874d-9da6-5676-a57e-fe26a8bc24bc
-- title:
--   P2 M Global Theory HL Term Phase hf smul left  0ae23e27fd7e: P2 M Global Theory HL Term Phase hf smul left  0ae23e27fd7e
-- statement:
--   The P2 M Global Theory HL Term Phase hf smul left  0ae23e27fd7e construction uses the P2 M Global Theory HL Term Phase hf smul left  0ae23e27fd7e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LocalTermWeightEqCharacterMulInv.lean#L106-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LocalTermWeightEqCharacterMulInv.lean#L106-L109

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

theorem P2M_GlobalTheory_HL_TermPhase_hf_smul_left__0ae23e27fd7e {F E : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [CommRing E] [Algebra F E]
    [TopologicalSpace E] (L : Loc.LocE F E) {n : ℕ} (Hm : Matrix (Fin n) (Fin n) E) (a : E) (x y : Fin n → E) :
    hf L Hm (a • x) y = a * hf L Hm x y := by sorry

alias «GlobalTheory».«HL».«TermPhase».«hf_smul_left'» := P2M_GlobalTheory_HL_TermPhase_hf_smul_left__0ae23e27fd7e
