-- Prove2me | Theorems.hex_80.hex_70.Thm_Kahana2026_target_range
-- name    : Kahana2026.target_range
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T21:49:05.540113+00:00
-- url     : https://prove2.me/theorems/807000d2-3651-5216-9906-287c0440faa4
-- title:
--   Equation (11): RRS_i <= tau_i <= Prop_i
-- statement:
--   For nonnegative utilities the target lies between the round robin share and the proportional share.
-- source:
--   I. Kahana, An Algorithm for Fair and Pareto Optimal Public Decisions, arXiv:2612.24407 (2026), Equation (11)

import Definitions.hex_c4.hex_d7.Def_Kahana2026_Defs
import Mathlib

namespace Kahana2026

open Finset

theorem target_range {I : Type} [Fintype I] [Nonempty I] {m : ℕ} {A : Fin m → Type}
    [∀ t, Fintype (A t)] [∀ t, Nonempty (A t)] (u : I → (t : Fin m) → A t → ℝ)
    (hu : ∀ i t a, 0 ≤ u i t a) (i : I) :
    rrsOf (Fintype.card I) m (rv u i) ≤ tau u i ∧ tau u i ≤ propShare u i := by
  sorry

end Kahana2026
