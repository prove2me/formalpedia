-- Prove2me | Theorems.hex_72.hex_1a.Thm_Sublemma_MO_mo_331760
-- name    : Sublemma.MO.mo_331760
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T19:43:59.32482+00:00
-- url     : https://prove2.me/theorems/721a7f85-6d30-5e67-bc62-51229d7e4a36
-- title:
--   Two reflection rules on the unit interval
-- statement:
--   Find real functions $P,Q$ such that $P(x)\ne0$ and $(P(x)-x)^2=x^2$ on $(0,1)$. On $(1/2,1)$ require $Q=P$ and $x^2>(1-x)^2$. On $(0,1/2)$ require $Q(x)\ne1$, $Q(x)\ne P(x)$ and $(Q(x)-x)^2=(1-x)^2>x^2$. Also show that $(1/2,1)$ is infinite and $x\mapsto x^2+1$ is injective there.
-- source:
--   https://mathoverflow.net/questions/331760

import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Sublemma.MO
theorem mo_331760 :
    ∃ P Q : ℝ → ℝ,
      (∀ x ∈ Set.Ioo (0 : ℝ) 1, P x ≠ 0 ∧ (P x - x)^2 + 1 = x^2 + 1) ∧
      (∀ x ∈ Set.Ioo (1/2 : ℝ) 1, Q x ≠ 0 ∧ (Q x - x)^2 + 1 = x^2 + 1 ∧
        x^2 + 1 > (1 - x)^2 + 1 ∧ P x = Q x) ∧
      (∀ x ∈ Set.Ioo (0 : ℝ) (1/2), Q x ≠ 1 ∧
        (Q x - x)^2 + 1 = (1 - x)^2 + 1 ∧
        x^2 + 1 < (1 - x)^2 + 1 ∧ P x ≠ Q x) ∧
      (Set.Ioo (1/2 : ℝ) 1).Infinite ∧
      Set.InjOn (fun x : ℝ => x^2 + 1) (Set.Ioo (1/2 : ℝ) 1) := by sorry
end Sublemma.MO
