-- Prove2me | Theorems.hex_bf.hex_0d.Thm_Sabau2026_section_param
-- name    : Sabau2026.section_param
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-08T07:30:22.527681+00:00
-- url     : https://prove2.me/theorems/bf0d25fe-12ff-5276-8fda-0a21fafb1a46
-- title:
--   Proof of Theorem 1: parametrisation of the section $\Sigma$
-- statement:
--   $(Wx+d)_1=0$ if and only if $x=(0,0,6/19)+s_1(1,-3,0)+s_2(1,0,2)$ for some $s_1,s_2$.
-- source:
--   S. Sabau, A counterexample to a conjecture on the global exponential stability of linear-threshold networks, arXiv:2612.10134v1 (2026), Proof of Theorem 1, Section

import Definitions.hex_71.hex_b4.Def_Sabau2026_Defs
import Mathlib

namespace Sabau2026

open Matrix in
theorem section_param (x : Fin 3 → ℝ) :
    (W0 *ᵥ x + d0) 0 = 0 ↔
      ∃ s₁ s₂ : ℝ, x = ![0, 0, 6 / 19] + s₁ • ![1, -3, 0] + s₂ • ![1, 0, 2] := by sorry

end Sabau2026
