-- Prove2me | Theorems.hex_71.hex_89.Thm_GlobalTheory_DegCmp_le_sqrt_mul_pow_of_sq_le
-- name    : GlobalTheory.DegCmp.le_sqrt_mul_pow_of_sq_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:33:33.773459+00:00
-- url     : https://prove2.me/theorems/71896c3e-ed8b-55b8-a9c7-c434e35b8037
-- title:
--   Deg Cmp: le sqrt mul pow of sq le
-- statement:
--   The Deg Cmp construction uses the le sqrt mul pow of sq le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralDegreeOfNormBound.lean#L11-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralDegreeOfNormBound.lean#L11-L27

import Mathlib
import Definitions.hex_84.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Multiplier
import Definitions.hex_57.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeDegreeGrowthChowFormIntegralityStatement
import Definitions.hex_37.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralDegreeOfNormBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open GlobalTheory GlobalTheory.DegCmp
open Polynomial

theorem GlobalTheory.DegCmp.le_sqrt_mul_pow_of_sq_le {n : ℕ} (τ : ℕ) (x y C : ℝ) (u : Fin n → ℝ) (hx : 0 ≤ x) (hu : ∀ i, 0 ≤ u i)
    (h : y ^ 2 ≤ C * (∑ i, u i ^ 2) ^ τ) :
    x ^ τ * y ≤ Real.sqrt (max C 0) * (1 + ∑ i, x * u i) ^ τ := by sorry
