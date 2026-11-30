-- Prove2me | Theorems.hex_c8.hex_0d.Thm_GlobalTheory_LeviAlgebra_trace_mul_mul
-- name    : GlobalTheory.LeviAlgebra.trace_mul_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:31:02.52829+00:00
-- url     : https://prove2.me/theorems/c80d06bd-7fd1-5339-bdfa-9f8099373a68
-- title:
--   Levi Algebra: trace mul mul
-- statement:
--   The Levi Algebra construction uses the trace mul mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsAlgebraIsotropicFlagSelfAdjointLevi.lean#L13-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsAlgebraIsotropicFlagSelfAdjointLevi.lean#L13-L23

import Mathlib
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_13.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAlgebraIsotropicFlagSelfAdjointLevi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexOrder
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
noncomputable section
open GlobalTheory GlobalTheory.LeviAlgebra
variable {n : ℕ}

theorem GlobalTheory.LeviAlgebra.trace_mul_mul (a b : Matrix (Fin n) (Fin n) ℂ) :
    LinearMap.trace ℂ _ (LinearMap.mulLeft ℂ a ∘ₗ LinearMap.mulRight ℂ b) = a.trace * b.trace := by sorry
