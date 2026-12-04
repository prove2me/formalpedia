-- Prove2me | Theorems.hex_6c.hex_2e.Thm_GlobalTheory_FrameAssemble_Jm_apply
-- name    : GlobalTheory.FrameAssemble.Jm_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T02:09:21.560171+00:00
-- url     : https://prove2.me/theorems/6c2eb734-141e-5ea1-9ba4-3ca2e471341c
-- title:
--   Frame Assemble: Jm apply
-- statement:
--   The Frame Assemble construction uses the Jm apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianFrameOrthogonalExtension.lean#L18-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianFrameOrthogonalExtension.lean#L18-L23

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

theorem GlobalTheory.FrameAssemble.Jm_apply (p q : ℕ) (a b : Ix p q) : Jm p q a b =
    match a, b with
    | .inl i, .inl j => if i = j then 1 else 0
    | .inr i, .inr j => if i = j then -1 else 0
    | _, _ => 0 := by sorry
