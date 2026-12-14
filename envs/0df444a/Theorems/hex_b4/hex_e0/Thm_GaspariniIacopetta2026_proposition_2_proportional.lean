-- Prove2me | Theorems.hex_b4.hex_e0.Thm_GaspariniIacopetta2026_proposition_2_proportional
-- name    : GaspariniIacopetta2026.proposition_2_proportional
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T00:05:25.603853+00:00
-- url     : https://prove2.me/theorems/b4e07917-f485-5759-a9fe-1986185a1849
-- title:
--   Proposition 2, part 3: the proportional allocation costs at most (1-eps)^(-b) L
-- statement:
--   For 0 < eps < 1, Lambda = -ln(1 - eps) and b = 1 + alpha/2, the allocation x_t = Lambda w_t/W has guaranteed cost at most (1 - eps)^(-b) W^(1+alpha)/Lambda^alpha.
-- source:
--   A. Gasparini, D. Iacopetta, Classical checkpoints in quantum reasoning: tight bounds on restart cost and reliability, arXiv:2612.07470 (2026), Proposition 2, part 3, Appendix A

import Definitions.hex_5b.hex_07.Def_GaspariniIacopetta2026_Defs
import Mathlib

namespace GaspariniIacopetta2026

open Finset

theorem proposition_2_proportional {T : ℕ} (al ε : ℝ) (a q : Fin T → ℝ) (hal : 0 < al)
    (hε : 0 < ε ∧ ε < 1) (ha : ∀ t, 0 < a t) (hq : ∀ t, 0 < q t) (hT : 0 < T) :
    let w : Fin T → ℝ := fun t => (a t / q t ^ (1 + al)) ^ (1 / (1 + al))
    let W := ∑ t, w t
    let Λ := -Real.log (1 - ε)
    guaranteedCost al a q (fun t => q t * (1 - Real.exp (-(Λ * w t / W))))
      ≤ (1 - ε) ^ (-(1 + al / 2)) * (W ^ (1 + al) / Λ ^ al) := by
  sorry

end GaspariniIacopetta2026
