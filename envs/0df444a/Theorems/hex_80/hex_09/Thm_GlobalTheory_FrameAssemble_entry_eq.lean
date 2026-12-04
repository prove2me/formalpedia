-- Prove2me | Theorems.hex_80.hex_09.Thm_GlobalTheory_FrameAssemble_entry_eq
-- name    : GlobalTheory.FrameAssemble.entry_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T02:11:48.102873+00:00
-- url     : https://prove2.me/theorems/800913c2-40d6-55e8-b316-daa71fa9eb67
-- title:
--   Frame Assemble: entry eq
-- statement:
--   The Frame Assemble construction uses the entry eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianFrameOrthogonalExtension.lean#L8-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianFrameOrthogonalExtension.lean#L8-L12

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cc.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianFrameOrthogonalExtension
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift Formalism.BasicNotions.TH Matrix
open GlobalTheory GlobalTheory.FrameAssemble

theorem GlobalTheory.FrameAssemble.entry_eq {m α β : Type} [Fintype m] (A : Matrix m α ℂ) (M : Matrix m m ℂ) (B : Matrix m β ℂ) (a : α) (b : β) :
    (Aᵀ * M * B.map star) a b = (fun i => A i a) ⬝ᵥ M *ᵥ star (fun i => B i b) := by sorry
