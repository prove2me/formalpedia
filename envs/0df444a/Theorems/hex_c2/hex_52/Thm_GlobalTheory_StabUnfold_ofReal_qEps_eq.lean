-- Prove2me | Theorems.hex_c2.hex_52.Thm_GlobalTheory_StabUnfold_ofReal_qEps_eq
-- name    : GlobalTheory.StabUnfold.ofReal_qEps_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T21:09:22.306607+00:00
-- url     : https://prove2.me/theorems/c25269ba-4b24-5f26-9536-9306791ede38
-- title:
--   Stab Unfold: of Real q Eps eq
-- statement:
--   The Stab Unfold construction uses the of Real q Eps eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsOrthComplementOfUnitVectorAtRealPlace.lean#L11-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsOrthComplementOfUnitVectorAtRealPlace.lean#L11-L19

import Mathlib
import Definitions.hex_d5.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsFinEmb
import Definitions.hex_d7.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsOrthComplementOfUnitVectorAtRealPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.GaussMean GlobalTheory.StabUnfold
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.StabUnfold

theorem GlobalTheory.StabUnfold.ofReal_qEps_eq {n : ℕ} (ε : Fin n → Bool) (y : Fin n → ℂ) :
    ((qEps ε y : ℝ) : ℂ) = star y ⬝ᵥ (Formalism.REAL.Jm ε *ᵥ y) := by sorry
