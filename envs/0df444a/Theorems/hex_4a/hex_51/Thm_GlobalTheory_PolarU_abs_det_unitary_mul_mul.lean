-- Prove2me | Theorems.hex_4a.hex_51.Thm_GlobalTheory_PolarU_abs_det_unitary_mul_mul
-- name    : GlobalTheory.PolarU.abs_det_unitary_mul_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T01:16:40.373189+00:00
-- url     : https://prove2.me/theorems/4a51898d-3436-5621-855e-82a73d53a2fc
-- title:
--   Polar U: abs det unitary mul mul
-- statement:
--   The Polar U construction uses the abs det unitary mul mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AbsDetUnitaryMulMul.lean#L11-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AbsDetUnitaryMulMul.lean#L11-L50

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_cb.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousExptPY
import Definitions.hex_04.hex_41.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AbsDetUnitaryMulMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.PolarU Matrix MeasureTheory
open GlobalTheory GlobalTheory.PolarU
open Kronecker

theorem GlobalTheory.PolarU.abs_det_unitary_mul_mul : ∀ (p q : ℕ), ∀ U ∈ Matrix.unitaryGroup (Fin p) ℂ, ∀ V ∈ Matrix.unitaryGroup (Fin q) ℂ, ∀ T : (Fin p → Fin q → ℂ) →ₗ[ℝ] (Fin p → Fin q → ℂ), (∀ B, Matrix.of (T B) = U * Matrix.of B * V) → |LinearMap.det T| = 1 := by sorry
