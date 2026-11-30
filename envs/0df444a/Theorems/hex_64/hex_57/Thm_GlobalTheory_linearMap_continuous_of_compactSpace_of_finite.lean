-- Prove2me | Theorems.hex_64.hex_57.Thm_GlobalTheory_linearMap_continuous_of_compactSpace_of_finite
-- name    : GlobalTheory.linearMap_continuous_of_compactSpace_of_finite
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:38:46.530948+00:00
-- url     : https://prove2.me/theorems/64571d6b-d8db-48aa-942b-4107f4bad630
-- title:
--   Global Theory: linear Map continuous of compact Space of finite
-- statement:
--   The Global Theory construction uses the linear Map continuous of compact Space of finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LinearMapContinuousOfCompactSpaceOfFinite.lean#L5-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LinearMapContinuousOfCompactSpaceOfFinite.lean#L5-L15

import Mathlib
import Definitions.hex_da.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LinearMapContinuousOfCompactSpaceOfFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory

theorem GlobalTheory.linearMap_continuous_of_compactSpace_of_finite
    {O : Type} [CommRing O] [TopologicalSpace O] [CompactSpace O] {M M' : Type}
    [AddCommGroup M] [Module O M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [ContinuousSMul O M] [T2Space M] [Module.Finite O M] [AddCommGroup M'] [Module O M']
    [TopologicalSpace M'] [IsTopologicalAddGroup M'] [ContinuousSMul O M']
    (f : M →ₗ[O] M') : Continuous f := by sorry
