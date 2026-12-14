-- Prove2me | Theorems.hex_81.hex_3f.Thm_GaspariniIacopetta2026_product_bound
-- name    : GaspariniIacopetta2026.product_bound
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T00:03:32.817737+00:00
-- url     : https://prove2.me/theorems/813f8191-122c-5cef-b92d-2f9a11c90446
-- title:
--   Product bound: per-round kernel errors e_t compose to 1 - prod (1 - e_t)
-- statement:
--   If the conclusion kernels of round t differ by at most e_t <= 1 in total variation for every premise, the joint distributions of the first n conclusions differ by at most 1 - prod_{t<n} (1 - e_t).
-- source:
--   A. Gasparini, D. Iacopetta, Classical checkpoints in quantum reasoning: tight bounds on restart cost and reliability, arXiv:2612.07470 (2026), Theorem 1, proof (product bound of Abate, Redig and Tkachev)

import Definitions.hex_5b.hex_07.Def_GaspariniIacopetta2026_Defs
import Mathlib

namespace GaspariniIacopetta2026

open Finset

theorem product_bound {C : Type*} [Fintype C] [DecidableEq C] (c0 : C) (K K' : ℕ → C → C → ℝ)
    (hK : ∀ t c, IsDist (K t c)) (hK' : ∀ t c, IsDist (K' t c)) (e : ℕ → ℝ)
    (he : ∀ t c, tv (K t c) (K' t c) ≤ e t) (he1 : ∀ t, e t ≤ 1)
    (n : ℕ) :
    tv (joint c0 K n) (joint c0 K' n) ≤ 1 - ∏ t ∈ Finset.range n, (1 - e t) := by
  sorry

end GaspariniIacopetta2026
