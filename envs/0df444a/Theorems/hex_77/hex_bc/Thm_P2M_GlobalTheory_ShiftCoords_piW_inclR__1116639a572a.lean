-- Prove2me | Theorems.hex_77.hex_bc.Thm_P2M_GlobalTheory_ShiftCoords_piW_inclR__1116639a572a
-- name    : P2M_GlobalTheory_ShiftCoords_piW_inclR__1116639a572a
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:01:46.635871+00:00
-- url     : https://prove2.me/theorems/77bcd10e-1999-547d-b32c-1d4129495116
-- title:
--   P2 M Global Theory Shift Coords pi W incl R  1116639a572a: P2 M Global Theory Shift Coords pi W incl R  1116639a572a
-- statement:
--   The P2 M Global Theory Shift Coords pi W incl R  1116639a572a construction uses the P2 M Global Theory Shift Coords pi W incl R  1116639a572a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBFlipShifted.lean#L26-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBFlipShifted.lean#L26-L28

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

theorem P2M_GlobalTheory_ShiftCoords_piW_inclR__1116639a572a {v : Pl F} (τ : E →ₐ[F] Fv F v) (x : E) : piW τ (inclR (F := F) (AF F) x) = τ x := by sorry

alias «GlobalTheory».«ShiftCoords».«piW_inclR'» := P2M_GlobalTheory_ShiftCoords_piW_inclR__1116639a572a
