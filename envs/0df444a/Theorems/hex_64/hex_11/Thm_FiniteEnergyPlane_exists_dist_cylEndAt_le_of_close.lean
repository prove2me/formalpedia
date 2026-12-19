-- Prove2me | Theorems.hex_64.hex_11.Thm_FiniteEnergyPlane_exists_dist_cylEndAt_le_of_close
-- name    : FiniteEnergyPlane.exists_dist_cylEndAt_le_of_close
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-19T08:00:16.757054+00:00
-- url     : https://prove2.me/theorems/641193ce-a1c8-50cf-8ee3-7775dfdaf581
-- title:
--   Nearby punctured-disk ends are uniformly close in a common cylindrical coordinate
-- statement:
--   Let $E$ be a normed space, $T>0$, $x:\mathbb R\to E$ continuous and $T$-periodic, and $d,c\in\mathbb R$. Let $f_0$ be a continuous map from the punctured closed disk $0<|w-z_0|\le r$ to $\mathbb R\times E$ with
--   $$f_0\big(z_0+e^{-2\pi(s+it)}\big)-\big(-Ts+d,\;x(-Tt+c)\big)\to 0\quad(s\to\infty)$$
--   uniformly in $t$.
--
--   For every $b>0$ there is $\varepsilon>0$ with the following property. Let $0<\eta\le\varepsilon$, $|z-z_0|<\eta$, and let $f$ be continuous on $\{|w-z_0|\le r\}\setminus\{z\}$ such that
--
--   * $|f(z+e^{-2\pi(s+it)})-f_0(z_0+e^{-2\pi(s+it)})|<\eta$ whenever $e^{-2\pi s}<2\eta$;
--   * $|f(w)-f_0(w)|<\eta$ whenever $|w-z_0|\le r$, $|w-z|\ge\eta$ and $|w-z_0|\ge\eta$.
--
--   Then $|f(z+e^{-2\pi(s+it)})-f_0(z_0+e^{-2\pi(s+it)})|\le b$ for all $(s,t)$ with $e^{-2\pi s}\le r/2$.
--
--   **Role.** Passes from the closeness of punctured disks used in Hofer–Wysocki–Zehnder (1999), § 11 (equal cylindrical coordinates very near the punctures, equal points elsewhere) to closeness in one cylindrical coordinate on the whole end. No holomorphicity is involved.
--
--   **Formalization note.** `cylEndAt z s t` is $z+e^{-2\pi(s+it)}$.
-- source:
--   H. Hofer, K. Wysocki, E. Zehnder, Properties of pseudoholomorphic curves in symplectisations III: Fredholm theory (1999), Section 11; H. Hofer, K. Wysocki, E. Zehnder, Finite energy cylinders of small area, Ergodic Theory Dynam. Systems 22 (2002)

import Definitions.hex_10.hex_9f.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff Real

/-- Uniform closeness on a whole cylindrical end. Let `f₀` be continuous on `0 < |w - z₀| ≤ r` with
values in `ℝ × E` and `f₀(z₀ + e^{-2π(s+it)}) - (-Ts + d, x(-Tt + c)) → 0` uniformly in `t` as `s → ∞`, where
`T > 0` and `x` is continuous and `T`-periodic. For every `b > 0` there is `ε > 0` such that, for
`0 < η ≤ ε`: if `|z - z₀| < η`, `f` is continuous on the closed disk minus `z`, the values of `f` and `f₀` at
equal cylindrical coordinates around `z` and `z₀` are `η`-close when `e^{-2πs} < 2η`, and their values at
equal points at distance at least `η` from `z` and `z₀` are `η`-close, then the values at equal
cylindrical coordinates are `b`-close whenever `e^{-2πs} ≤ r/2`. -/
theorem exists_dist_cylEndAt_le_of_close {E : Type*} [NormedAddCommGroup E] (T : ℝ)
    (hT : 0 < T) (d c : ℝ) (x : ℝ → E) (hx : Continuous x) (hxT : Function.Periodic x T) (z₀ : ℂ)
    (r : ℝ) (hr : 0 < r) (f₀ : ℂ → ℝ × E) (hf₀ : ContinuousOn f₀ (closedBall z₀ r \ {z₀}))
    (hlim : ∀ ε > 0, ∃ s₀ : ℝ, ∀ s ≥ s₀, ∀ t : ℝ,
      dist (f₀ (cylEndAt z₀ s t)) (-T * s + d, x (-T * t + c)) ≤ ε) :
    ∀ b > 0, ∃ ε > 0, ∀ η : ℝ, 0 < η → η ≤ ε → ∀ (z : ℂ) (f : ℂ → ℝ × E), dist z z₀ < η →
      ContinuousOn f (closedBall z₀ r \ {z}) →
      (∀ s t : ℝ, Real.exp (-(2 * π * s)) < 2 * η →
        dist (f (cylEndAt z s t)) (f₀ (cylEndAt z₀ s t)) < η) →
      (∀ w ∈ closedBall z₀ r, η ≤ dist w z → η ≤ dist w z₀ → dist (f w) (f₀ w) < η) →
      ∀ s t : ℝ, Real.exp (-(2 * π * s)) ≤ r / 2 →
        dist (f (cylEndAt z s t)) (f₀ (cylEndAt z₀ s t)) ≤ b := by
  sorry

end FiniteEnergyPlane
