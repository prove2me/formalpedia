-- Prove2me | Theorems.hex_ca.hex_b1.Thm_one_way_pure_level_product_moment
-- name    : one_way_pure_level_product_moment
-- status  : Proved
-- author  : @Abhishek Anand
-- created : 2026-12-03T02:26:50.158717+00:00
-- url     : https://prove2.me/theorems/cab18d0b-6956-50bb-924c-2225c818b6bf
-- title:
--   An even-moment bound for pure levels of finite product spaces
-- statement:
--   Let $\mu$ be a probability mass function on a finite set $\Omega$, let $I$ be a finite coordinate set, and let $f:\Omega^I\to\mathbb R$. The coordinate noise kernel is $T_\rho=E+\rho(\mathrm{Id}-E)$, where $E$ averages one coordinate against $\mu$. Suppose $f$ is a pure level-$d$ function, so that applying $T_\rho$ in every coordinate gives $\rho^d f$ for every real $\rho$.
--
--   For each $S\subseteq I$, apply $\mathrm{Id}-E$ to the coordinates in $S$, leave the other coordinates alone, and then fix the coordinates of $S$ arbitrarily. Suppose that every resulting function has squared $L^2$ norm at most $\Gamma^2$ under the remaining product measure. Then for every integer $s\ge2$,
--   $$\mathbb E_{x\sim\mu^I}[f(x)^{2s}]\le ((16s)^d\Gamma)^{2s}.$$
--   The estimate controls high moments using bounds that hold on every coordinate restriction.
-- source:
--   Abhishek Anand, Exponential quantum advantage in one-way communication for a total Boolean function, Hexagon 2612.00252v1 (2026), Lean companion, OneWay/ProductMoment.lean, theorem pure_of_eigen (https://hexagonmath.org/abs/2612.00252v1). The finite-product hypercontractivity certificate is from Rares Buhai, SumOfSquares, Toolkit/Product/Hypercontractivity.lean, commit 5a99d854396fd0c28fbf8af0346983e46400f655 (https://github.com/raresbuhai/sos-lean/tree/5a99d854396fd0c28fbf8af0346983e46400f655).

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
open Finset

theorem one_way_pure_level_product_moment
    {ι Ω : Type} [Fintype ι] [DecidableEq ι] [Fintype Ω] [DecidableEq Ω]
    (μ : Ω → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hμ1 : ∑ x, μ x = 1)
    (s : ℕ) (hs : 2 ≤ s) (level : ℕ) (f : (ι → Ω) → ℝ) (Γ : ℝ) :
    let avg (g : (ι → Ω) → ℝ) := ∑ x, (∏ i, μ (x i)) * g x
    let op (k : ι → Ω → Ω → ℝ) (x : ι → Ω) := ∑ y, (∏ i, k i (x i) (y i)) * f y
    let idK (u v : Ω) : ℝ := if u = v then 1 else 0
    let centered (u v : Ω) := idK u v - μ v
    let noise (ρ : ℝ) := op (fun _ u v => μ v + ρ * centered u v)
    let deriv (S : Finset ι) := op (fun i => if i ∈ S then centered else idK)
    (∀ ρ x, noise ρ x = ρ^level * f x) →
    (∀ (S : Finset ι) (z : ι → Ω), avg (fun y => (deriv S (S.piecewise z y))^2) ≤ Γ^2) →
    avg (fun x => f x ^ (2*s)) ≤ ((16*(s:ℝ))^level * Γ)^(2*s)
 := by sorry
