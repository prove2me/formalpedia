-- Prove2me | Theorems.hex_a2.hex_cf.Thm_GaspariniIacopetta2026_proposition_2_lower
-- name    : GaspariniIacopetta2026.proposition_2_lower
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T00:01:53.510783+00:00
-- url     : https://prove2.me/theorems/a2cfc7ff-7de8-565f-b2d8-988e3e3437e7
-- title:
--   Proposition 2, part 3: guaranteed cost at least W^(1+alpha)/Lambda^alpha
-- statement:
--   For g_t(eta) = a_t eta^(-alpha), every allocation with 0 < eta_t < q_t and sum_t -ln(1 - eta_t/q_t) <= Lambda has guaranteed cost at least L = W^(1+alpha)/Lambda^alpha, with W = sum_t (a_t/q_t^(1+alpha))^(1/(1+alpha)).
-- source:
--   A. Gasparini, D. Iacopetta, Classical checkpoints in quantum reasoning: tight bounds on restart cost and reliability, arXiv:2612.07470 (2026), Proposition 2, part 3, Appendix A

import Definitions.hex_5b.hex_07.Def_GaspariniIacopetta2026_Defs
import Mathlib

namespace GaspariniIacopetta2026

open Finset

theorem proposition_2_lower {T : ℕ} (al Λ : ℝ) (a q η : Fin T → ℝ) (hal : 0 < al)
    (hΛ : 0 < Λ) (ha : ∀ t, 0 ≤ a t) (hη : ∀ t, 0 < η t ∧ η t < q t)
    (hbudget : ∑ t, logShare (q t) (η t) ≤ Λ) :
    (∑ t, (a t / q t ^ (1 + al)) ^ (1 / (1 + al))) ^ (1 + al) / Λ ^ al
      ≤ guaranteedCost al a q η := by
  sorry

end GaspariniIacopetta2026
