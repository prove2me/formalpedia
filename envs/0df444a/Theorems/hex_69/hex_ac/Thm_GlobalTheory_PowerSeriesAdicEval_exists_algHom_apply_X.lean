-- Prove2me | Theorems.hex_69.hex_ac.Thm_GlobalTheory_PowerSeriesAdicEval_exists_algHom_apply_X
-- name    : GlobalTheory.PowerSeriesAdicEval.exists_algHom_apply_X
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:00:54.816903+00:00
-- url     : https://prove2.me/theorems/69ac8df1-5e79-48fe-8a0a-2982a2ea1a03
-- title:
--   Power Series Adic Eval: exists alg Hom apply X
-- statement:
--   The Power Series Adic Eval construction uses the exists alg Hom apply X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AlgHomExtOfIsHausdorff.lean#L7-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AlgHomExtOfIsHausdorff.lean#L7-L18

import Mathlib
import Definitions.hex_ac.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgHomExtOfIsHausdorff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PowerSeriesAdicEval
open PowerSeries

theorem GlobalTheory.PowerSeriesAdicEval.exists_algHom_apply_X {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (I : Ideal A) [h : IsAdicComplete I A] {y : A} (hy : y ∈ I) :
    ∃ ev : PowerSeries R →ₐ[R] A, ev PowerSeries.X = y := by sorry
