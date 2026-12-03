-- Prove2me | Theorems.hex_8d.hex_c2.Thm_MindUploadDelay_bounded_variable_delay_sharp_block_bound
-- name    : MindUploadDelay.bounded_variable_delay_sharp_block_bound
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T04:30:01.349261+00:00
-- url     : https://prove2.me/theorems/8dc21c2b-6dd9-5bd1-93a1-b7b8f1826d17
-- title:
--   Sharp blockwise decay of restart error with bounded variable feedback delay
-- statement:
--   Let $d\ge 0$ be the maximum delay in steps and $L=d+1$. Fix a total gain $0\le q<1$, a disturbance floor $R\in\mathbb R$, and an initial excess bound $C\ge 0$. Let $a,b\ge 0$ with $a+b=q$. Take a delay sequence $0\le\delta(t)\le d$ and a real error sequence with $e(i)\le R+C$ for $0\le i<L$. The subsequent steps satisfy
--   $$e(t+L)\le a e(t+d)+b e(t+d-\delta(t))+(1-q)R.$$
--
--   Show that the sequence never exceeds $R+Cq^{\lfloor n/L\rfloor}$ at step $n$. Also show sharpness for the class defined by the total gain: exhibit a run with equality at every step for the allowed split $a=0$, $b=q$ and maximal fixed delay.
--
--   For a nonnegative constant disturbance $\eta$, take $R=\eta/(1-q)$. This is a deterministic synthetic benchmark for delayed-feedback comparisons; sharpness is uniform over the allowed gain splits, not a claim about each fixed split or physiological feedback.
-- source:
--   mind-upload.com, Research guide, “Computation and body models” (vary feedback delay), https://mind-upload.com/action.html ; R10/MAM-BODY, https://github.com/yasufumi-nakata/mind-upload/blob/dda96aa4a9c0dd23a20d178ab84ca298f0020b9d/content/research_plan.py#L93-L94 . Mathematical background: E. Liz and J. B. Ferreiro (2002), A note on the global stability of generalized difference equations, §2, https://www.sciencedirect.com/science/article/pii/S0893965902000241 . This statement is a particular fixed-total-gain block bound, not a quotation of their theorem.

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace MindUploadDelay
theorem bounded_variable_delay_sharp_block_bound
    (d : Nat) (q R C : ℝ) (hq : 0 ≤ q) (hqc : q < 1) (hC : 0 ≤ C) :
    (∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = q →
      ∀ (δ : Nat → Nat) (e : Nat → ℝ),
      (∀ t, δ t ≤ d) →
      (∀ i, i ≤ d → e i ≤ R + C) →
      (∀ t, e (t + d + 1) ≤ a * e (t + d) +
        b * e (t + d - δ t) + (1 - q) * R) →
      ∀ n, e n ≤ R + C * q ^ (n / (d + 1))) ∧
    (∃ e : Nat → ℝ,
      (∀ i, i ≤ d → e i = R + C) ∧
      (∀ t, e (t + d + 1) = q * e t + (1 - q) * R) ∧
      ∀ n, e n = R + C * q ^ (n / (d + 1))) := by sorry
end MindUploadDelay
