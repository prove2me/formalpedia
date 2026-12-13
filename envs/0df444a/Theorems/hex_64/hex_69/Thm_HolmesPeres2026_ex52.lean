-- Prove2me | Theorems.hex_64.hex_69.Thm_HolmesPeres2026_ex52
-- name    : HolmesPeres2026.ex52
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T17:35:27.648229+00:00
-- url     : https://prove2.me/theorems/6469fcf3-869f-5e5c-9098-5c69584c75d8
-- title:
--   Example 5.2: $E_A[\tau]=1-\alpha+(1+\beta)/\alpha+\alpha/\beta$
-- statement:
--   For the chain on $\{A,B\}$ that jumps $A\to B$ w.p. $\alpha$ and $B\to A$ w.p. $\beta$ (else holds), $0<\alpha,\beta\le1$, started at $A$, and $\tau$ the first time both states have been visited at least twice: $E_A[\tau]=1-\alpha+\frac{1+\beta}\alpha+\frac\alpha\beta$.
-- source:
--   M. Holmes, Y. Peres, Monotonicity of multiple-cover times under uniform speed-up, arXiv:2612.04666v1 (2026), Section 5.2, equation (5.1)

import Definitions.hex_79.hex_6c.Def_HolmesPeres2026_Defs
import Mathlib

namespace HolmesPeres2026

theorem ex52 {α β : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) (hβ : β ∈ Set.Ioc (0 : ℝ) 1) :
    expCover (twoState α β) 0 (fun _ => 2) = 1 - α + (1 + β) / α + α / β := by sorry

end HolmesPeres2026
