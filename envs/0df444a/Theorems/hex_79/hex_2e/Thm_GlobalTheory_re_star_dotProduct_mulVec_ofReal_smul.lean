-- Prove2me | Theorems.hex_79.hex_2e.Thm_GlobalTheory_re_star_dotProduct_mulVec_ofReal_smul
-- name    : GlobalTheory.re_star_dotProduct_mulVec_ofReal_smul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:34:33.425211+00:00
-- url     : https://prove2.me/theorems/792e4463-4970-5b3d-90c3-b0e6dedddd11
-- title:
--   Global Theory: re star dot Product mul Vec of Real smul
-- statement:
--   The Global Theory construction uses the re star dot Product mul Vec of Real smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PosDefUniformBoundsNearPoint.lean#L27-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PosDefUniformBoundsNearPoint.lean#L27-L32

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

theorem GlobalTheory.re_star_dotProduct_mulVec_ofReal_smul {n : Type} [Fintype n] (A : Matrix n n ℂ) (t : ℝ)
    (w : n → ℂ) :
    (star ((t : ℂ) • w) ⬝ᵥ A *ᵥ ((t : ℂ) • w)).re = t ^ 2 * (star w ⬝ᵥ A *ᵥ w).re := by sorry
