-- Prove2me | Theorems.hex_d8.hex_c7.Thm_GlobalTheory_CofactorOrder_mulVec_eq_zero_of_det
-- name    : GlobalTheory.CofactorOrder.mulVec_eq_zero_of_det
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T14:01:16.54209+00:00
-- url     : https://prove2.me/theorems/d8c701aa-1a5f-4025-b27b-235b9964218d
-- title:
--   Cofactor Order: mul Vec eq zero of det
-- statement:
--   The Cofactor Order construction uses the mul Vec eq zero of det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsNotXPowDvdAdjugateOfFirstOrderKernel.lean#L21-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsNotXPowDvdAdjugateOfFirstOrderKernel.lean#L21-L24

import Mathlib
import Definitions.hex_18.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsNotXPowDvdAdjugateOfFirstOrderKernel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Matrix
open GlobalTheory
open GlobalTheory.CofactorOrder
variable {K : Type} [Field K] {n : Type} [Fintype n] [DecidableEq n]

theorem GlobalTheory.CofactorOrder.mulVec_eq_zero_of_det {P : Matrix n n K} (hP : P.det = 1) {v : n → K}
    (h : P *ᵥ v = 0) : v = 0 := by sorry
