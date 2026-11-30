-- Prove2me | Theorems.hex_6e.hex_77.Thm_NullConeGravity_schwarzschild_static_cap_joint_boost
-- name    : NullConeGravity.schwarzschild_static_cap_joint_boost
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-30T06:20:13.128258+00:00
-- url     : https://prove2.me/theorems/6e7768c4-0708-56f6-8180-6d7f4611dc4e
-- title:
--   Schwarzschild constant-time cap normal and joint boost
-- statement:
--   Let $M\ge 0$, $R>0$ and $0<\epsilon<1$ with $2M<\epsilon R$. Use a regular angular chart of the Schwarzschild exterior and the capped outgoing ray with $r(u)=\epsilon R+u$ and $T(u)=T_0+x_M(r(u))-x_M(\epsilon R)$, where $x_M(r)=r+2M\log(r-2M)$. At each cut $\epsilon\le v=r/R\le1$ write $f=1-2M/r$. The future null tangent $K=f^{-1}\partial_T+\partial_r$ has unit radial slope and $fK^T=1$. The unique future unit normal of the constant-$T$ cap through the cut is $n=f^{-1/2}\partial_T$. Its pairing with the cap-normalized tangent is $-g(n,K)=f^{-1/2}>0$, so the logarithm entering the joint term of Eq. (A.18) is $\log(-g(n,K))=-\tfrac12\log f$.
-- source:
--   https://arxiv.org/html/2611.34924v1#A1.E18 Venkatesa Chandrasekaran, arXiv:2611.34924v1, Eq. (A.18). Schwarzschild metric from Physlib, affine collar from the accepted round clock and geometry from Prove2Me Trial 78.

import Definitions.hex_b2.hex_49.Def_PhyslibSchwarzschildExteriorCoordinates
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

open GeneralRelativity GeneralRelativity.Schwarzschild Set
open scoped BigOperators

theorem NullConeGravity.schwarzschild_static_cap_joint_boost (S : SchwarzschildSpacetime) (R ε t₀ θ φ : ℝ)
    (hM : 0 ≤ S.M) (hR : 0 < R) (hε : 0 < ε) (hε₁ : ε < 1)
    (hcap : 2 * S.M < ε * R) (hθ : Real.sin θ ≠ 0) :
    let r := fun s : ℝ => ε * R + s
    let u := fun v : ℝ => R * v - ε * R
    let tortoise := fun x : ℝ => x + 2 * S.M * Real.log (x - 2 * S.M)
    let x := fun s : ℝ => ![t₀ + tortoise (r s) - tortoise (ε * R), r s, θ, φ]
    let K := fun s : ℝ => ![(S.metricFn (r s))⁻¹, 1, 0, 0]
    let g := fun z a b : Fin 4 → ℝ => ∑ i, ∑ j, S.toCoordinateMetric.g z i j * a i * b j
    ∀ v ∈ Icc ε 1,
      let s := u v
      let F := S.metricFn (r s)
      let n : Fin 4 → ℝ := ![(Real.sqrt F)⁻¹, 0, 0, 0]
      x s ∈ S.toCoordinateMetric.domain ∧
      (0 < K s 0 ∧ F * K s 0 = 1 ∧ K s 1 = 1 ∧ g (x s) (K s) (K s) = 0) ∧
      (∀ a : Fin 4 → ℝ,
        (0 < a 0 ∧ g (x s) a a = -1 ∧ ∀ b : Fin 4 → ℝ, b 0 = 0 → g (x s) a b = 0)
          ↔ a = n) ∧
      (0 < -g (x s) n (K s) ∧ -g (x s) n (K s) = (Real.sqrt F)⁻¹ ∧
        Real.log (-g (x s) n (K s)) = -(Real.log F) / 2) := by sorry
