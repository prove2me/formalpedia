-- Prove2me | Theorems.hex_ac.hex_28.Thm_Kyprianou_Ch05_residualProbabilityVanishesV1
-- name    : Kyprianou.Ch05.residualProbabilityVanishesV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T20:32:09.835503+00:00
-- url     : https://prove2.me/theorems/ac280402-0ddc-4da3-8cf2-a4c3229338a2
-- title:
--   Residual probability exhaustion
-- statement:
--   Residual probability exhaustion
-- source:
--   Kyprianou (2006), Theorem 5.7, supporting lemma

import Mathlib
open MeasureTheory Filter Set
open scoped NNReal ENNReal BigOperators
set_option autoImplicit false

theorem Kyprianou.Ch05.residualProbabilityVanishesV1
    (p : Real → Real) (m : Nat → Real → Real) (M : Nat → Real)
    (hp : ∀ x, 0 ≤ p x)
    (hbound : ∀ n : Nat, ∀ᶠ x : Real in atTop, p x ≤ 1-m n x)
    (hlim : ∀ n : Nat, Tendsto (m n) atTop (nhds (M n)))
    (hexhaust : ∀ e : Real, 0 < e → ∃ n : Nat, 1-e < M n) :
    Tendsto p atTop (nhds 0) := by sorry
