-- Prove2me | Theorems.hex_6f.hex_68.Thm_StudentTeacher976_Adaptivity_qualitative_sublinear_monotone_fixed_points
-- name    : StudentTeacher976.Adaptivity.qualitative_sublinear_monotone_fixed_points
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T07:12:10.413628+00:00
-- url     : https://prove2.me/theorems/6f68094f-6498-5623-a95d-a40edf037453
-- title:
--   Exact size fixed points from qualitative sublinearity
-- statement:
--   Let $g:\mathbb N\to\mathbb N$ be nondecreasing and positive on positive inputs. Suppose $g$ is qualitatively sublinear:
--
--   $$\lim_{m\to\infty}\frac{g(m)}m=0.$$
--
--   Then every positive integer $n$ admits a positive integer $k$ such that
--
--   $$k=g(nk).$$
--
--   This isolates the fixed-point existence argument in Appendix A. The power-law assumption in the source implies qualitative sublinearity, but a specific rate, unboundedness, and computability are unnecessary for existence. They are used separately for the quantitative and computational size-conversion conclusions.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Appendix A pp39–40: h_n(k)=g(n*k)-k, g(n*k)/(n*k) tends to zero, eventual negative endpoint and monotone discrete zero crossing. Generalized existence argument using precisely qualitative sublinearity and positivity instead of the stronger power-law rate.

import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.Basic
set_option autoImplicit false
open Filter
open scoped Topology

theorem StudentTeacher976.Adaptivity.qualitative_sublinear_monotone_fixed_points (g : ℕ → ℕ) (hg : Monotone g)
    (hpos : ∀ m : ℕ, 0 < m → 1 ≤ g m)
    (hsub : Tendsto (fun m : ℕ => (g m : ℝ)/(m : ℝ)) atTop (𝓝 0))
    (n : ℕ) (hn : 0 < n) : ∃ k : ℕ, 0 < k ∧ k = g (n*k) := by sorry
