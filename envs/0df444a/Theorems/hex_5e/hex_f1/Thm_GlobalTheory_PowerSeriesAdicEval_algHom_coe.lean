-- Prove2me | Theorems.hex_5e.hex_f1.Thm_GlobalTheory_PowerSeriesAdicEval_algHom_coe
-- name    : GlobalTheory.PowerSeriesAdicEval.algHom_coe
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:01:01.572525+00:00
-- url     : https://prove2.me/theorems/5ef17668-1a41-42e0-86d0-5babe7dac31d
-- title:
--   Power Series Adic Eval: alg Hom coe
-- statement:
--   The Power Series Adic Eval construction uses the alg Hom coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AlgHomExtOfIsHausdorff.lean#L20-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AlgHomExtOfIsHausdorff.lean#L20-L27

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

theorem GlobalTheory.PowerSeriesAdicEval.algHom_coe {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (f : PowerSeries R →ₐ[R] A) (p : Polynomial R) :
    f (p : PowerSeries R) = Polynomial.aeval (f PowerSeries.X) p := by sorry
