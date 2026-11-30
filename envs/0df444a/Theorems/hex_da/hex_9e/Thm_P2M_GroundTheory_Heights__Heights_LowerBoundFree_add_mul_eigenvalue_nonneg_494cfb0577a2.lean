-- Prove2me | Theorems.hex_da.hex_9e.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_add_mul_eigenvalue_nonneg_494cfb0577a2
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_add_mul_eigenvalue_nonneg_494cfb0577a2
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:51:41.572467+00:00
-- url     : https://prove2.me/theorems/da9e3bb2-7e1f-584b-b91e-876b3c44bff5
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free add mul eigenvalue nonneg 494cfb0577a2: P2 M Ground Theory Heights  Heights Lower Bound Free add mul eigenvalue nonneg 494cfb0577a2
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free add mul eigenvalue nonneg 494cfb0577a2 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free add mul eigenvalue nonneg 494cfb0577a2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/LoewnerDetBound.lean#L11-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/LoewnerDetBound.lean#L11-L31

import Mathlib
import Definitions.hex_15.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_LoewnerDetBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open Matrix
open scoped MatrixOrder ComplexOrder
variable {n : Type*} [Fintype n] [DecidableEq n]

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_add_mul_eigenvalue_nonneg_494cfb0577a2 {M : Matrix n n ℂ} (hM : M.IsHermitian) {a b : ℝ}
    (h : ((a : ℂ) • (1 : Matrix n n ℂ) + (b : ℂ) • M).PosSemidef) (i : n) :
    0 ≤ a + b * hM.eigenvalues i := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«add_mul_eigenvalue_nonneg» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_add_mul_eigenvalue_nonneg_494cfb0577a2
