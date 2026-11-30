-- Prove2me | Theorems.hex_4f.hex_65.Thm_GlobalTheory_setIntegral_unitCube_eq_of_torus_parametrisations
-- name    : GlobalTheory.setIntegral_unitCube_eq_of_torus_parametrisations
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:35:44.81726+00:00
-- url     : https://prove2.me/theorems/4f656b50-178b-4212-b6d4-ca3d4aad77f4
-- title:
--   Global Theory: set Integral unit Cube eq of torus parametrisations
-- statement:
--   The Global Theory construction uses the set Integral unit Cube eq of torus parametrisations property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorusIntegralChangeOfParametrization.lean#L7-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorusIntegralChangeOfParametrization.lean#L7-L100

import Mathlib
import Definitions.hex_83.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusIntegralChangeOfParametrization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set
open scoped ContDiff
open GlobalTheory

theorem GlobalTheory.setIntegral_unitCube_eq_of_torus_parametrisations :
    ∀ (ι X : Type) [Fintype ι] [TopologicalSpace X] [T2Space X] (e e' : (ι → ℝ) → X), Continuous e → Continuous e' → (∀ x y, e x = e y ↔ ∀ i, ∃ n : ℤ, x i - y i = n) → (∀ x y, e' x = e' y ↔ ∀ i, ∃ n : ℤ, x i - y i = n) → Set.range e = Set.range e' → (∀ x x' y y', e x = e' x' → e y = e' y' → e (x + y) = e' (x' + y')) → ∀ F : X → ℂ, ContinuousOn F (Set.range e) → ∫ x in Icc (0 : ι → ℝ) 1, F (e x) = ∫ x in Icc (0 : ι → ℝ) 1, F (e' x) := by sorry
