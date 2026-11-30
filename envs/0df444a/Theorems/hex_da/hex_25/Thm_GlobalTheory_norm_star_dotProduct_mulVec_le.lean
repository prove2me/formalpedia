-- Prove2me | Theorems.hex_da.hex_25.Thm_GlobalTheory_norm_star_dotProduct_mulVec_le
-- name    : GlobalTheory.norm_star_dotProduct_mulVec_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:34:05.282365+00:00
-- url     : https://prove2.me/theorems/da25b318-3d77-4368-81d2-2626ea4b6445
-- title:
--   Global Theory: norm star dot Product mul Vec le
-- statement:
--   The Global Theory construction uses the norm star dot Product mul Vec le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PosDefUniformBoundsNearPoint.lean#L7-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PosDefUniformBoundsNearPoint.lean#L7-L25

import Mathlib
import Definitions.hex_cb.hex_05.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PosDefUniformBoundsNearPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped Topology ComplexOrder
open GlobalTheory

theorem GlobalTheory.norm_star_dotProduct_mulVec_le {n : Type} [Fintype n] (A : Matrix n n ℂ) (u : n → ℂ) :
    ‖star u ⬝ᵥ A *ᵥ u‖ ≤ (∑ i, ∑ j, ‖A i j‖) * ‖u‖ ^ 2 := by sorry
