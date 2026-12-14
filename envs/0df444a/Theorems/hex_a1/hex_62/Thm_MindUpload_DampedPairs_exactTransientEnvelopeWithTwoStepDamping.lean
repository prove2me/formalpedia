-- Prove2me | Theorems.hex_a1.hex_62.Thm_MindUpload_DampedPairs_exactTransientEnvelopeWithTwoStepDamping
-- name    : MindUpload.DampedPairs.exactTransientEnvelopeWithTwoStepDamping
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-14T10:30:04.917618+00:00
-- url     : https://prove2.me/theorems/a16209d3-ff10-52b0-9e7c-41dc7679e7b9
-- title:
--   Sharp odd-tick amplification under an every-two-tick damping guarantee
-- statement:
--   A closed-loop simulation restart has normalized error magnitude $x_0=1$ and nonnegative error magnitudes $x_n$ at all later ticks. An audit establishes two separate deterministic inequalities for every index $n$: $x_{n+1}\le Gx_n$ and $x_{n+2}\le Rx_n$. Here $G\ge0$ is the permitted one-tick amplification and $0\le R\le G^2$ is the two-tick factor. The damping case is $R<1$, but a one-tick excursion is possible if $G>1$.
--
--   Prove that the sharp pointwise envelope is
--   $$
--   x_{2k}\le R^k,\qquad x_{2k+1}\le G R^k\qquad(k\ge0),
--   $$
--   and that one sequence attains the bounds at every index simultaneously while satisfying both inequalities at every starting index, including odd indices. For example, a simulation with $G=2$ and $R=1/4$ can double the initial error at the first tick despite the two-tick damping rule.
--
--   These are assumptions about an error-magnitude trace, not guarantees that a given biological or simulated controller satisfies them. No assumption of a linear state-update equation is made.
-- source:
--   https://mind-upload.com/science.html

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace MindUpload.DampedPairs

def admissible (g r : ℝ) (x : ℕ → ℝ) : Prop :=
  x 0 = 1 ∧ (∀ n, 0 ≤ x n) ∧
    (∀ n, x (n+1) ≤ g * x n) ∧ (∀ n, x (n+2) ≤ r * x n)

def envelope (g r : ℝ) (n : ℕ) : ℝ :=
  r^(n/2) * (if n%2=0 then 1 else g)

theorem exactTransientEnvelopeWithTwoStepDamping (g r : ℝ)
    (hg : 0 ≤ g) (hr : 0 ≤ r) (hgg : r ≤ g*g) :
    (∀ x, admissible g r x → ∀ n, x n ≤ envelope g r n) ∧
      admissible g r (envelope g r) := by sorry
end MindUpload.DampedPairs
