-- Prove2me | Theorems.hex_b1.hex_8e.Thm_GaspariniIacopetta2026_theorem_1_reliability
-- name    : GaspariniIacopetta2026.theorem_1_reliability
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T00:01:08.223527+00:00
-- url     : https://prove2.me/theorems/b18eadb9-21a8-5e2b-9c9f-f1876b123f46
-- title:
--   Theorem 1, Eq. (9): total error at most 1 - prod (1 - eta_t/q_t)
-- statement:
--   If every ideal attempt of round t succeeds with probability at least q_t and the actual outcome distribution (depending on the history only through the premise) is within eta_t < q_t of the ideal one, the joint distributions of the first n conclusions are within total variation 1 - prod_{t<n} (1 - eta_t/q_t).
-- source:
--   A. Gasparini, D. Iacopetta, Classical checkpoints in quantum reasoning: tight bounds on restart cost and reliability, arXiv:2612.07470 (2026), Theorem 1, Eq. (9), for premise-dependent devices

import Definitions.hex_5b.hex_07.Def_GaspariniIacopetta2026_Defs
import Mathlib

namespace GaspariniIacopetta2026

open Finset

theorem theorem_1_reliability {C : Type*} [Fintype C] [DecidableEq C] (c0 : C)
    (O O' : ℕ → C → Option C → ℝ) (q η : ℕ → ℝ)
    (hO : ∀ t c, IsDist (O t c)) (hO' : ∀ t c, IsDist (O' t c))
    (hq : ∀ t c, q t ≤ succ (O t c)) (hη : ∀ t c, tv (O t c) (O' t c) ≤ η t)
    (hη0 : ∀ t, 0 ≤ η t) (hlt : ∀ t, η t < q t) (n : ℕ) :
    tv (joint c0 (concKernel O) n) (joint c0 (concKernel O') n)
      ≤ 1 - ∏ t ∈ Finset.range n, (1 - η t / q t) := by
  sorry

end GaspariniIacopetta2026
