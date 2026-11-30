-- Prove2me | Theorems.hex_bd.hex_68.Thm_RH_Transport_RetunedHeight_uniform_height_after_degree
-- name    : RH.Transport.RetunedHeight.uniform_height_after_degree
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-28T17:35:19.399241+00:00
-- url     : https://prove2.me/theorems/bd68fa48-78ac-5c87-baba-8dcc96fab41e
-- title:
--   One height exponent after the common moment degree
-- statement:
--   Suppose the stated height choice is available after any nonnegative common moment degree. If each indexed moment admits its own bound proportional to (1 + Z^(2τ))^J, and is monotone in that bound, then one height exponent works for all indices and each bound grows at most as a constant times Z^t.
-- source:
--   https://prove2.me/theorems/46e66f1e-1703-4eb1-bf87-7d4008d868b5

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Filter

theorem RH.Transport.RetunedHeight.uniform_height_after_degree {I : Type*} (moment : I → ℝ → ℝ → ℝ → Prop)
    (t cost eps : ℝ)
    (height_choice : ∀ J : ℝ, 0 ≤ J → ∃ τ : ℝ,
      0 < τ ∧ τ < (1 / 200 : ℝ) / 2 ∧ 4 * τ < (1 / 200 : ℝ) * cost ∧
      τ < t ∧ 2 * τ * (1 + J) ≤ t ∧ τ * (2 + 4 * eps) < t)
    (mono : ∀ i Z τ C D, 1 < Z → C ≤ D → moment i Z τ C → moment i Z τ D)
    (arithmetic : ∃ J : ℕ, ∀ i, ∃ C : ℝ, 0 < C ∧ ∀ᶠ Z : ℝ in atTop,
      1 < Z ∧ ∀ τ : ℝ, 0 ≤ τ → moment i Z τ (C * (1 + Z ^ (2 * τ)) ^ J)) :
    ∃ τ : ℝ, 0 < τ ∧ τ < (1 / 200 : ℝ) / 2 ∧ 4 * τ < (1 / 200 : ℝ) * cost ∧
      τ < t ∧ 2 * τ ≤ t ∧ τ * (2 + 4 * eps) < t ∧
      ∀ i, ∃ C : ℝ, 0 < C ∧ ∀ᶠ Z : ℝ in atTop, 1 < Z ∧ moment i Z τ (C * Z ^ t) := by sorry
