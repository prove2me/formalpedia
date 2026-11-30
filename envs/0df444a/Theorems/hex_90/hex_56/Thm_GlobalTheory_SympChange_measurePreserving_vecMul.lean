-- Prove2me | Theorems.hex_90.hex_56.Thm_GlobalTheory_SympChange_measurePreserving_vecMul
-- name    : GlobalTheory.SympChange.measurePreserving_vecMul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:11:18.589135+00:00
-- url     : https://prove2.me/theorems/9056cdf3-e2f8-569e-a24f-dfa05f6bd61c
-- title:
--   Symp Change: measure Preserving vec Mul
-- statement:
--   The Symp Change construction uses the measure Preserving vec Mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralSymplecticPreimageEq.lean#L16-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralSymplecticPreimageEq.lean#L16-L36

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

theorem GlobalTheory.SympChange.measurePreserving_vecMul {g : ℕ} (γ : Sp g) :
    MeasurePreserving (fun x : Fl g => x ᵥ* γ.mat) volume volume := by sorry
