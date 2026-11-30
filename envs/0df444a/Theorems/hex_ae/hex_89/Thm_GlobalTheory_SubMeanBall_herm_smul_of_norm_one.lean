-- Prove2me | Theorems.hex_ae.hex_89.Thm_GlobalTheory_SubMeanBall_herm_smul_of_norm_one
-- name    : GlobalTheory.SubMeanBall.herm_smul_of_norm_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:05:50.621573+00:00
-- url     : https://prove2.me/theorems/ae89abff-8d55-425e-b921-287a1554a886
-- title:
--   Sub Mean Ball: herm smul of norm one
-- statement:
--   The Sub Mean Ball construction uses the herm smul of norm one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MeanValueHolomorphicEllipsoid.lean#L18-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MeanValueHolomorphicEllipsoid.lean#L18-L24

import Mathlib
import Definitions.hex_80.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeanValueHolomorphicEllipsoid
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped ComplexOrder
open GlobalTheory GlobalTheory.SubMeanBall

theorem GlobalTheory.SubMeanBall.herm_smul_of_norm_one {g : ℕ} (Hm : Matrix (Fin g) (Fin g) ℂ) (c : ℂ) (hc : ‖c‖ = 1)
    (w : Fin g → ℂ) :
    (c • w) ⬝ᵥ Hm.mulVec (star (c • w)) = w ⬝ᵥ Hm.mulVec (star w) := by sorry
