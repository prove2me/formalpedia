-- Prove2me | Theorems.hex_7b.hex_b4.Thm_Kahana2026_pre_rv_m
-- name    : Kahana2026.pre_rv_m
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T21:35:36.2843+00:00
-- url     : https://prove2.me/theorems/7bb41aca-8fc1-547e-9a60-7a2ac7c09ab9
-- title:
--   Equation (3): the ranked maxima sum to the sum of the issue maxima
-- statement:
--   The sum of the first m ranked maxima equals sum_t peak u i t.
-- source:
--   I. Kahana, An Algorithm for Fair and Pareto Optimal Public Decisions, arXiv:2612.24407 (2026), Equation (3)

import Definitions.hex_c4.hex_d7.Def_Kahana2026_Defs
import Mathlib

namespace Kahana2026

open Finset

theorem pre_rv_m {I : Type} [Fintype I] {m : ℕ} {A : Fin m → Type} [∀ t, Fintype (A t)]
    [∀ t, Nonempty (A t)] (u : I → (t : Fin m) → A t → ℝ) (i : I) :
    pre (rv u i) m = ∑ t, peak u i t := by
  sorry

end Kahana2026
