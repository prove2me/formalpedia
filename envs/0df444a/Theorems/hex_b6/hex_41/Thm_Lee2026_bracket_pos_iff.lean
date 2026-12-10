-- Prove2me | Theorems.hex_b6.hex_41.Thm_Lee2026_bracket_pos_iff
-- name    : Lee2026.bracket_pos_iff
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T19:35:35.568258+00:00
-- url     : https://prove2.me/theorems/b6411f19-e062-5e73-b6cd-b215d704f5d5
-- title:
--   The bracket of Lemma 3.2 is positive iff $v^*-v_k>\delta_{\mathrm{eff}}(\theta_k)$
-- statement:
--   For all real $\delta,\theta,a$: $(1+\theta^2)a-(1-\theta^2)\delta>0$ if and only if $a>\delta(1-\theta^2)/(1+\theta^2)$.
-- source:
--   J. Lee, Projection compensates for an overestimated Polyak target, arXiv:2612.04757v1 (2026), Section 3, the display after Lemma 3.2

import Definitions.hex_3c.hex_fa.Def_Lee2026_Defs
import Mathlib

namespace Lee2026

open RealInnerProductSpace

theorem bracket_pos_iff (δ θ a : ℝ) :
    0 < (1 + θ ^ 2) * a - (1 - θ ^ 2) * δ ↔ deltaEff δ θ < a := by sorry

end Lee2026
