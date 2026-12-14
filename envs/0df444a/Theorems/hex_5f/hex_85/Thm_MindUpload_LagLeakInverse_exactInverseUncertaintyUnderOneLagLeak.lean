-- Prove2me | Theorems.hex_5f.hex_85.Thm_MindUpload_LagLeakInverse_exactInverseUncertaintyUnderOneLagLeak
-- name    : MindUpload.LagLeakInverse.exactInverseUncertaintyUnderOneLagLeak
-- status  : Open
-- author  : @Yasufumi Nakata
-- created : 2026-12-14T12:38:32.906116+00:00
-- url     : https://prove2.me/theorems/5f85d2bd-0b40-5120-b5f2-1faf97c5257e
-- title:
--   Sharp inverse uncertainty for a readout with one-tick carryover
-- statement:
--   In a simplified observation model with a known one-tick carryover coefficient $a\ge0$, the noiseless readout at time $n+1$ is $x_{n+1}+a x_n$ for a real latent trace $x$. Compare two candidate traces that agree at time zero, and let $d_n$ be their difference. Suppose every pair of candidate noiseless readouts differs by at most $E\ge0$, so that $d_0=0$ and $|d_{n+1}+a d_n|\le E$ for all $n$. For example, if the two candidates fit the same observed record with pointwise error at most $\varepsilon$, then one may take $E=2\varepsilon$.
--
--   Prove that the exact worst-case gap at any time $n$ is
--   $$
--   |d_n|\le E\sum_{j=0}^{n-1}a^j,
--   $$
--   with the empty sum equal to zero, and prove that a single admissible difference trace attains equality at every time. In the formalization the right-hand side is represented by the recursion $B_0=0$, $B_{n+1}=E+aB_n$.
--
--   This audits uncertainty in recovering a latent trace from temporal mixing, rather than assuming noise cancels between samples. It assumes a known coefficient and a shared initial value; it does not assert that a real recording device has only one tick of carryover.
-- source:
--   https://mind-upload.com/science.html

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace MindUpload.LagLeakInverse

def radius (a e : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => e+a*radius a e n

def plausibleGap (a e : ℝ) (d : ℕ → ℝ) : Prop :=
  d 0 = 0 ∧ ∀ n, |d (n+1) + a*d n| ≤ e

theorem exactInverseUncertaintyUnderOneLagLeak (a e : ℝ) (ha : 0 ≤ a) (he : 0 ≤ e) :
    (∀ d, plausibleGap a e d → ∀ n, |d n| ≤ radius a e n) ∧
    (∃ d, plausibleGap a e d ∧ ∀ n, |d n| = radius a e n) := by sorry
end MindUpload.LagLeakInverse
