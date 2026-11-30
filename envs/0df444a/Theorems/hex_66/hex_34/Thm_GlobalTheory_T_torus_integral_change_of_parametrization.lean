-- Prove2me | Theorems.hex_66.hex_34.Thm_GlobalTheory_T_torus_integral_change_of_parametrization
-- name    : GlobalTheory.T.torus_integral_change_of_parametrization
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T01:39:29.292997+00:00
-- url     : https://prove2.me/theorems/6634e4c1-da0e-4721-9ec6-6c0ae88147d1
-- title:
--   T: torus integral change of parametrization
-- statement:
--   The T construction uses the torus integral change of parametrization property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorusIntegralChangeOfParametrizationStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorusIntegralChangeOfParametrizationStatement.lean#L7-L8

import Mathlib
import Definitions.hex_83.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusIntegralChangeOfParametrization
import Mathlib
import Definitions.hex_17.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusIntegralChangeOfParametrizationStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.torus_integral_change_of_parametrization : ∀ (ι X : Type) [Fintype ι] [TopologicalSpace X] [T2Space X] (e e' : (ι → ℝ) → X), Continuous e → Continuous e' → (∀ x y, e x = e y ↔ ∀ i, ∃ n : ℤ, x i - y i = n) → (∀ x y, e' x = e' y ↔ ∀ i, ∃ n : ℤ, x i - y i = n) → Set.range e = Set.range e' → (∀ x x' y y', e x = e' x' → e y = e' y' → e (x + y) = e' (x' + y')) → ∀ F : X → ℂ, ContinuousOn F (Set.range e) → ∫ x in Icc (0 : ι → ℝ) 1, F (e x) = ∫ x in Icc (0 : ι → ℝ) 1, F (e' x) := by sorry
