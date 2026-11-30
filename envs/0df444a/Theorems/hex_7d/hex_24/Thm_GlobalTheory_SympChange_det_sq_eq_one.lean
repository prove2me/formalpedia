-- Prove2me | Theorems.hex_7d.hex_24.Thm_GlobalTheory_SympChange_det_sq_eq_one
-- name    : GlobalTheory.SympChange.det_sq_eq_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:11:48.314085+00:00
-- url     : https://prove2.me/theorems/7d246035-3e08-42d7-b233-3e8d2d0069c1
-- title:
--   Symp Change: det sq eq one
-- statement:
--   The Symp Change construction uses the det sq eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralSymplecticPreimageEq.lean#L8-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralSymplecticPreimageEq.lean#L8-L10

import Mathlib
import Definitions.hex_eb.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapApply
import Definitions.hex_1e.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralSymplecticPreimageEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped ContDiff
open GlobalTheory GlobalTheory.SympChange

theorem GlobalTheory.SympChange.det_sq_eq_one {g : ℕ} (γ : Sp g) : γ.mat.det ^ 2 = 1 := by sorry
