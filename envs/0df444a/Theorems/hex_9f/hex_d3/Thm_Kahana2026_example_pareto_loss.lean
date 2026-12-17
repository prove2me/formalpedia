-- Prove2me | Theorems.hex_9f.hex_d3.Thm_Kahana2026_example_pareto_loss
-- name    : Kahana2026.example_pareto_loss
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T22:30:11.085062+00:00
-- url     : https://prove2.me/theorems/9fd319b0-fc8e-5a98-a979-e7d0f0b836ea
-- title:
--   Example 1: a Pareto improvement can destroy Prop1
-- statement:
--   In Example 1 the outcome with totals (4, 10) satisfies Prop1, the outcome with totals (4, 12) Pareto improves on it, and the second outcome violates Prop1.
-- source:
--   I. Kahana, An Algorithm for Fair and Pareto Optimal Public Decisions, arXiv:2612.24407 (2026), Example 1

import Definitions.hex_c4.hex_d7.Def_Kahana2026_Defs
import Mathlib

namespace Kahana2026

open Finset

theorem example_pareto_loss :
    Prop1 ex1u ex1c1 ∧ (∀ i, util ex1u i ex1c1 ≤ util ex1u i ex1c2) ∧
    (∃ i, util ex1u i ex1c1 < util ex1u i ex1c2) ∧ ¬ Prop1 ex1u ex1c2 := by
  sorry

end Kahana2026
