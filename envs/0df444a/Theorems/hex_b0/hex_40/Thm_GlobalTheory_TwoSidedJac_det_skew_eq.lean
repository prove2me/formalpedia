-- Prove2me | Theorems.hex_b0.hex_40.Thm_GlobalTheory_TwoSidedJac_det_skew_eq
-- name    : GlobalTheory.TwoSidedJac.det_skew_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:18:55.314627+00:00
-- url     : https://prove2.me/theorems/b0406c76-f0ec-45dd-b531-09fdff7f383d
-- title:
--   Two Sided Jac: det skew eq
-- statement:
--   The Two Sided Jac construction uses the det skew eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LinearIndependentSkew.lean#L99-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LinearIndependentSkew.lean#L99-L122

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_c9.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LinearIndependentSkew
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
open GlobalTheory GlobalTheory.TwoSidedJac
open Kronecker
variable {a : ℕ} {ι : Type} [Fintype ι]

theorem GlobalTheory.TwoSidedJac.det_skew_eq
    (L : skewAdjoint.submodule ℝ (Matrix (Fin a) (Fin a) ℂ) →ₗ[ℝ]
      skewAdjoint.submodule ℝ (Matrix (Fin a) (Fin a) ℂ))
    (F : Matrix (Fin a) (Fin a) ℂ →ₗ[ℂ] Matrix (Fin a) (Fin a) ℂ)
    (h : ∀ T, (L T : Matrix (Fin a) (Fin a) ℂ) = F T) :
    ((LinearMap.det L : ℝ) : ℂ) = LinearMap.det F := by sorry
