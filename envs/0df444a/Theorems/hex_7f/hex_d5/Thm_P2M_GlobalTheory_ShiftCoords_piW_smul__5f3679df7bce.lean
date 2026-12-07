-- Prove2me | Theorems.hex_7f.hex_d5.Thm_P2M_GlobalTheory_ShiftCoords_piW_smul__5f3679df7bce
-- name    : P2M_GlobalTheory_ShiftCoords_piW_smul__5f3679df7bce
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:01:51.350553+00:00
-- url     : https://prove2.me/theorems/7fd53831-c173-580d-8313-0f00b80be775
-- title:
--   P2 M Global Theory Shift Coords pi W smul  5f3679df7bce: P2 M Global Theory Shift Coords pi W smul  5f3679df7bce
-- statement:
--   The P2 M Global Theory Shift Coords pi W smul  5f3679df7bce construction uses the P2 M Global Theory Shift Coords pi W smul  5f3679df7bce property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBFlipShifted.lean#L16-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBFlipShifted.lean#L16-L24

import Mathlib
import Definitions.hex_be.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarOIsAddHaar
import Definitions.hex_cb.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsLocIsoRefl
import Definitions.hex_79.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBFlipShifted
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.StdPairLoc
open GlobalTheory.Doubling (absE absEv unitFin ideleAt)
noncomputable section
open GlobalTheory GlobalTheory.ShiftCoords
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem P2M_GlobalTheory_ShiftCoords_piW_smul__5f3679df7bce {v : Pl F} (τ : E →ₐ[F] Fv F v) (a : AF F) (z : AE F E) :
    piW τ (a • z) = evFin F v a * piW τ z := by sorry

alias «GlobalTheory».«ShiftCoords».«piW_smul'» := P2M_GlobalTheory_ShiftCoords_piW_smul__5f3679df7bce
