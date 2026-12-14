-- Prove2me | Theorems.hex_7a.hex_02.Thm_GaspariniIacopetta2026_proposition_2_unconstrained
-- name    : GaspariniIacopetta2026.proposition_2_unconstrained
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T00:05:02.300414+00:00
-- url     : https://prove2.me/theorems/7a020524-41ae-5c74-b5a7-f1d83739a749
-- title:
--   Proposition 2, part 2: the unconstrained optimum eta_t = alpha q_t/(1+alpha)
-- statement:
--   Every allocation with 0 < eta_t < q_t has guaranteed cost at least (1+alpha)^(1+alpha) alpha^(-alpha) sum_t a_t/q_t^(1+alpha); eta_t = alpha q_t/(1+alpha) attains it and uses the logarithmic budget T ln(1+alpha).
-- source:
--   A. Gasparini, D. Iacopetta, Classical checkpoints in quantum reasoning: tight bounds on restart cost and reliability, arXiv:2612.07470 (2026), Proposition 2, part 2

import Definitions.hex_5b.hex_07.Def_GaspariniIacopetta2026_Defs
import Mathlib

namespace GaspariniIacopetta2026

open Finset

theorem proposition_2_unconstrained {T : ℕ} (al : ℝ) (a q η : Fin T → ℝ) (hal : 0 < al)
    (ha : ∀ t, 0 ≤ a t) (hη : ∀ t, 0 < η t ∧ η t < q t) (hq : ∀ t, 0 < q t) :
    (1 + al) ^ (1 + al) * al ^ (-al) * ∑ t, a t / q t ^ (1 + al) ≤ guaranteedCost al a q η ∧
      guaranteedCost al a q (fun t => al * q t / (1 + al))
        = (1 + al) ^ (1 + al) * al ^ (-al) * ∑ t, a t / q t ^ (1 + al) ∧
      ∑ t, logShare (q t) (al * q t / (1 + al)) = T * Real.log (1 + al) := by
  sorry

end GaspariniIacopetta2026
