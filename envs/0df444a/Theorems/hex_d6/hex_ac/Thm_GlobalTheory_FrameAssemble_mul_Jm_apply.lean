-- Prove2me | Theorems.hex_d6.hex_ac.Thm_GlobalTheory_FrameAssemble_mul_Jm_apply
-- name    : GlobalTheory.FrameAssemble.mul_Jm_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T02:08:00.660567+00:00
-- url     : https://prove2.me/theorems/d6acd084-e45a-5125-872a-dfd590e5678b
-- title:
--   Frame Assemble: mul Jm apply
-- statement:
--   The Frame Assemble construction uses the mul Jm apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianFrameOrthogonalExtension.lean#L28-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianFrameOrthogonalExtension.lean#L28-L33

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cc.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianFrameOrthogonalExtension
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

theorem GlobalTheory.FrameAssemble.mul_Jm_apply {m : Type} {p q : ℕ} (D : Matrix m (Ix p q) ℂ) (i : m) (a : Ix p q) :
    (D * Jm p q) i a = match a with
      | .inl _ => D i a
      | .inr _ => - D i a := by sorry
