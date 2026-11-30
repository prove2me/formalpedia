-- Prove2me | Theorems.hex_c6.hex_31.Thm_GlobalTheory_PowerSeriesAdicEval_exists_eval_and_unique
-- name    : GlobalTheory.PowerSeriesAdicEval.exists_eval_and_unique
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T17:34:19.428683+00:00
-- url     : https://prove2.me/theorems/c6315641-b759-4eda-b6f4-dea9d382ad1f
-- title:
--   Power Series Adic Eval: exists eval and unique
-- statement:
--   The Power Series Adic Eval construction uses the exists eval and unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AlgHomExtOfIsHausdorff.lean#L46-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AlgHomExtOfIsHausdorff.lean#L46-L55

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

theorem GlobalTheory.PowerSeriesAdicEval.exists_eval_and_unique :
    ∀ (R A : Type) [CommRing R] [CommRing A] [Algebra R A] (y : A),
      IsAdicComplete (Ideal.span {y}) A →
        (∃ ev : PowerSeries R →ₐ[R] A, ev PowerSeries.X = y) ∧
          ∀ f f' : PowerSeries R →ₐ[R] A, f PowerSeries.X = f' PowerSeries.X →
            y ∣ f PowerSeries.X → f = f' := by sorry
