-- Prove2me | Theorems.hex_4f.hex_6e.Thm_GlobalTheory_ExpCartan_im_star_dotProduct_mulVec
-- name    : GlobalTheory.ExpCartan.im_star_dotProduct_mulVec
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T01:41:58.546722+00:00
-- url     : https://prove2.me/theorems/4f6e6da6-8654-54f8-944c-072b32b987a1
-- title:
--   Exp Cartan: im star dot Product mul Vec
-- statement:
--   The Exp Cartan construction uses the im star dot Product mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsLieAlgebraExpEqOfCommuteCartanInvolution.lean#L19-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsLieAlgebraExpEqOfCommuteCartanInvolution.lean#L19-L23

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_41.hex_89.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLieAlgebraExpEqOfCommuteCartanInvolution
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory GlobalTheory.ExpCartan
open scoped Matrix.Norms.L2Operator ComplexOrder

theorem GlobalTheory.ExpCartan.im_star_dotProduct_mulVec {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} (hM : Mᴴ = M)
    (x : Fin n → ℂ) : (star x ⬝ᵥ M *ᵥ x).im = 0 := by sorry
