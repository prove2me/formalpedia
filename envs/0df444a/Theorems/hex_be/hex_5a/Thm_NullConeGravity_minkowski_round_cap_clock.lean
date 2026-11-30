-- Prove2me | Theorems.hex_be.hex_5a.Thm_NullConeGravity_minkowski_round_cap_clock
-- name    : NullConeGravity.minkowski_round_cap_clock
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-30T05:33:01.553998+00:00
-- url     : https://prove2.me/theorems/be5a7cb5-f614-513b-8c26-83e86b5d9c42
-- title:
--   Null cone Eq. (3.27) — Clock of a round capped Minkowski diamond
-- statement:
--   Work in four-dimensional Minkowski spacetime in inertial coordinates and units with light speed one. Fix a radius $R>0$, cap fraction $0<\epsilon<1$, affine scale $k>0$, and a unit spatial direction $n$. The diamond has tips $(-R,0)$ and $(R,0)$. On the ray from the past tip, the event of areal radius $r$ is $(r-R,rn)$. The cap is at $r=\epsilon R$ and the corner is at $r=R$.
--
--   For $r=Rv$ with $\epsilon\le v\le1$, the ray is future-null from the past tip and remains in the causal past of the future tip. Its squared separation from the future tip is $4R^2(v-1)$. Under the affine parametrization $r=\epsilon R+ks$ its tangent is null and parallel in the inertial connection. Angular variations tangent to the unit sphere give the null screen, whose induced metric scales by $(Rv)^2$. The normalized screen metric has zero derivative on the cap-to-corner interval.
--
--   Writing $u(v)$ for the affine parameter at the cut of normalized radius $v$, the clock of Eq. (3.27) reads
--   $$
--   k\bigl(u(1)-u(\epsilon)\bigr)=(1-\epsilon)R.
--   $$
--   In particular the clock is independent of the positive affine scale $k$.
-- source:
--   Venkatesa Chandrasekaran, An algebraic quantization of gravity from the null cone, arXiv:2611.34924v1, §3.2, Eqs. (3.22), (3.25), (3.26)–(3.28), and the spherical case in §5.1. https://arxiv.org/html/2611.34924v1#S3.E27

import Definitions.hex_f1.hex_fe.Def_PhyslibMinkowskiCoordinates
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Basic

open GeneralRelativity Set
open scoped BigOperators

theorem NullConeGravity.minkowski_round_cap_clock (R ε k : ℝ)
    (hR : 0 < R) (hε : 0 < ε) (hε₁ : ε < 1) (hk : 0 < k)
    (n : Fin 3 → ℝ) (hn : ∑ i, n i * n i = 1) :
    let ρ := fun s : ℝ => ε * R + k * s
    let u := fun v : ℝ => (R * v - ε * R) / k
    let x := fun r : ℝ => Fin.cases (r - R) (fun i => r * n i)
    let e := x 0
    let f : Fin 4 → ℝ := Fin.cases R (fun _ => 0)
    let K : Fin 4 → ℝ := Fin.cases k (fun i => k * n i)
    let g := fun z a b : Fin 4 → ℝ => ∑ i, ∑ j, minkowskiCoordinateMetric.g z i j * a i * b j
    let screen := fun (v : ℝ) (a : Fin 3 → ℝ) => Fin.cases 0 (fun i => R * v * a i)
    (∀ v ∈ Icc ε 1,
      let z := x (R * v)
      0 ≤ z 0 - e 0 ∧ g z (z - e) (z - e) = 0 ∧
        0 ≤ f 0 - z 0 ∧ g z (f - z) (f - z) = 4 * R ^ 2 * (v - 1)) ∧
    (∀ s, g (x (ρ s)) K K = 0 ∧
      ∀ i, HasDerivAt (fun w => x (ρ w) i) (K i) s ∧
        (∑ j, ∑ l, minkowskiCoordinateMetric.christoffel (x (ρ s)) i j l * K j * K l) = 0) ∧
    (∀ v (a : Fin 3 → ℝ), (∑ j, n j * a j) = 0 →
      g (x (R * v)) K (screen v a) = 0 ∧
        ∀ i, HasDerivAt
          (fun t => Fin.cases (R * v - R) (fun j => R * v * (n j + t * a j)) i)
          (screen v a i) 0) ∧
    (∀ v (a b : Fin 3 → ℝ),
      g (x (R * v)) (screen v a) (screen v b) = (R * v) ^ 2 * ∑ i, a i * b i) ∧
    (∀ v ∈ Icc ε 1, ∀ a b : Fin 3 → ℝ,
      HasDerivAt (fun w => g (x (R * w)) (screen w a) (screen w b) / (R * w) ^ 2) 0 v) ∧
    (∀ v, ρ (u v) = R * v) ∧ k * (u 1 - u ε) = (1 - ε) * R := by sorry
