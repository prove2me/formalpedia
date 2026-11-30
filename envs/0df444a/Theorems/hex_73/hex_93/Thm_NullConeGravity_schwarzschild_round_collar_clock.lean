-- Prove2me | Theorems.hex_73.hex_93.Thm_NullConeGravity_schwarzschild_round_collar_clock
-- name    : NullConeGravity.schwarzschild_round_collar_clock
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-30T06:05:09.427819+00:00
-- url     : https://prove2.me/theorems/7393aede-9b07-5692-b964-02c11ac6b83f
-- title:
--   Round Schwarzschild collar clock
-- statement:
--   Let $M\ge 0$, $R>0$ and $0<\epsilon<1$, with $2M<\epsilon R$. On a regular angular chart of the exterior Schwarzschild metric put $f(r)=1-2M/r$ and $x_M(r)=r+2M\log(r-2M)$. The fixed-angle ray through the cap at $(T_0,\epsilon R)$ has $r(s)=\epsilon R+s$ and $T(s)=T_0+x_M(r(s))-x_M(\epsilon R)$. Its tangent $K=f^{-1}\partial_T+\partial_r$ is future directed, null and affinely geodesic, with $fK^T=1$ and $K^r=1$. The angular directions are orthogonal to $K$. The induced screen is $q=r^2\gamma$, where $\gamma=d\theta^2+\sin^2\theta\,d\phi^2$. Its affine derivative is $2r\gamma$, and the derivative of $r^{-2}q$ is zero. The areal chart $v=r/R$ has inverse parameter $u(v)=Rv-\epsilon R$, so the cap clock is zero and the corner reading is $u(1)-u(\epsilon)=(1-\epsilon)R$.
-- source:
--   Venkatesa Chandrasekaran, An algebraic quantization of gravity from the null cone, arXiv:2611.34924v1, section 3.2, equations (3.25)–(3.27). https://arxiv.org/html/2611.34924v1#S3.E27 Round exterior collar from Prove2Me physical-disproof Trial 78. Schwarzschild and coordinate geometry imported from Physlib.

import Definitions.hex_b2.hex_49.Def_PhyslibSchwarzschildExteriorCoordinates
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

open GeneralRelativity GeneralRelativity.Schwarzschild Set
open scoped BigOperators

theorem NullConeGravity.schwarzschild_round_collar_clock (S : SchwarzschildSpacetime) (R ε t₀ θ φ : ℝ)
    (hM : 0 ≤ S.M) (hR : 0 < R) (hε : 0 < ε) (hε₁ : ε < 1)
    (hcap : 2 * S.M < ε * R) (hθ : Real.sin θ ≠ 0) :
    let r := fun s : ℝ => ε * R + s
    let u := fun v : ℝ => R * v - ε * R
    let tortoise := fun x : ℝ => x + 2 * S.M * Real.log (x - 2 * S.M)
    let x := fun s : ℝ => ![t₀ + tortoise (r s) - tortoise (ε * R), r s, θ, φ]
    let K := fun s : ℝ => ![(S.metricFn (r s))⁻¹, 1, 0, 0]
    let screen := fun a : Fin 2 → ℝ => ![0, 0, a 0, a 1]
    let g := fun z a b : Fin 4 → ℝ => ∑ i, ∑ j, S.toCoordinateMetric.g z i j * a i * b j
    (∀ v, r (u v) = R * v) ∧
    (∀ v ∈ Icc ε 1,
      let s := u v
      x s ∈ S.toCoordinateMetric.domain ∧
      0 < K s 0 ∧ S.metricFn (r s) * K s 0 = 1 ∧ K s 1 = 1 ∧
      g (x s) (K s) (K s) = 0 ∧
      ∀ i, HasDerivAt (fun w => x w i) (K s i) s ∧
        HasDerivAt (fun w => K w i)
          (-(∑ j, ∑ l, S.toCoordinateMetric.christoffel (x s) i j l * K s j * K s l)) s) ∧
    (∀ s, ∀ a b : Fin 2 → ℝ,
      g (x s) (K s) (screen a) = 0 ∧
      g (x s) (screen a) (screen b) =
        (r s)^2 * (a 0 * b 0 + Real.sin θ ^ 2 * a 1 * b 1)) ∧
    (∀ v ∈ Icc ε 1, ∀ a b : Fin 2 → ℝ,
      HasDerivAt (fun w => g (x w) (screen a) (screen b))
        (2 * r (u v) * (a 0 * b 0 + Real.sin θ ^ 2 * a 1 * b 1)) (u v) ∧
      HasDerivAt (fun w => g (x w) (screen a) (screen b) / (r w)^2) 0 (u v)) ∧
    u ε = 0 ∧ u 1 - u ε = (1 - ε) * R := by sorry
