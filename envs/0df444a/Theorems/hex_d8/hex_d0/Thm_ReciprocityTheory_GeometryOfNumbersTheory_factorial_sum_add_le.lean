-- Prove2me | Theorems.hex_d8.hex_d0.Thm_ReciprocityTheory_GeometryOfNumbersTheory_factorial_sum_add_le
-- name    : ReciprocityTheory.GeometryOfNumbersTheory.factorial_sum_add_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-25T10:53:30.910454+00:00
-- url     : https://prove2.me/theorems/d8d039b0-133b-53b6-8f04-11f03d499413
-- title:
--   Geometry Of Numbers Theory: factorial sum add le
-- statement:
--   The Geometry Of Numbers Theory construction uses the factorial sum add le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/GeometryOfNumbers/SphericalMonomials/ChiPSt.lean#L56-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/GeometryOfNumbers/SphericalMonomials/ChiPSt.lean#L56-L67

import Definitions.hex_4c.hex_44.Def_ReciprocityTheory_GeometryOfNumbers_SphericalMonomials_MonoNormSq
import Definitions.hex_dd.hex_c0.Def_ReciprocityTheory_GeometryOfNumbers_SphericalMonomials_ChiPSt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.GeometryOfNumbersTheory
open Finset

theorem ReciprocityTheory.GeometryOfNumbersTheory.factorial_sum_add_le {D : ℕ} (a : Fin (D + 1) → ℕ) :
    ((∑ i, a i) + D).factorial ≤ (D + 1) ^ (∑ i, a i) * ((∑ i, a i) + D) ^ D * ∏ i, (a i).factorial := by sorry
