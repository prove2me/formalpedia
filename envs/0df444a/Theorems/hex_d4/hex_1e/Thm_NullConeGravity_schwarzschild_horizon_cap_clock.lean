-- Prove2me | Theorems.hex_d4.hex_1e.Thm_NullConeGravity_schwarzschild_horizon_cap_clock
-- name    : NullConeGravity.schwarzschild_horizon_cap_clock
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-30T07:22:04.321139+00:00
-- url     : https://prove2.me/theorems/d41eb815-2067-583a-ae87-27af0b10ff6f
-- title:
--   The round Schwarzschild horizon-to-cap affine clock
-- statement:
--   In the regular ingoing Eddington–Finkelstein Schwarzschild chart, let $R=2M>0$ and use a cap at $r=\epsilon R$, where $0<\epsilon<1$. At fixed ingoing time and polar angles define $r(u)=\epsilon R+u$ and $u(w)=R(w-\epsilon)$ for $w=r/R$. The curve has affine null tangent $\partial_r=-n$, where $n$ is the future inward null normal with $g(\ell,n)=-1$. The round screen has metric $r^2(\mathrm d\theta^2+\sin^2\theta\,\mathrm d\phi^2)$ and its radius-normalized metric is constant along the curve. The cap has $u=0$ and $\partial_u r=1$. For any finite reference measure of total mass $4\pi$ on the generator labels, the area is $A=4\pi R^2$ and the $R$-weighted mean horizon clock is $\bar u_* = R\int_\epsilon^1 \mathrm dw = (1-\epsilon)R=(1-\epsilon)\sqrt{A/(4\pi)}$.
-- source:
--   https://arxiv.org/html/2611.34924v1#S5.E52.2 Venkatesa Chandrasekaran, arXiv:2611.34924v1, Eqs. (3.27)–(3.28) and (5.52b), using the published ExactVacuumAtlas ingoing Schwarzschild geometry and the accepted Prove2Me optical transport and marginal-cut proofs.

import Definitions.hex_2c.hex_77.Def_Atlas_Schwarzschild_Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
open ExactVacuumAtlas ExactVacuumAtlas.Schwarzschild Filter MeasureTheory Set
open scoped BigOperators Interval Topology

theorem NullConeGravity.schwarzschild_horizon_cap_clock {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [IsFiniteMeasure μ]
    (hμ : μ.real univ = 4 * Real.pi) (M ε v θ φ : ℝ) (hM : 0 < M)
    (hε : 0 < ε) (hε₁ : ε < 1) (hθ : 0 < θ) (hθπ : θ < Real.pi) :
    let R := 2 * M
    let ρ := fun s : ℝ => ε * R + s
    let u := fun w : ℝ => R * w - ε * R
    let x := fun s : ℝ => ![v, ρ s, θ, φ]
    let k : Pt 4 := ![0, 1, 0, 0]
    let n : Pt 4 := ![0, -1, 0, 0]
    let ell := fun s : ℝ => ![1, (1 - 2 * M / ρ s) / 2, 0, 0]
    let screen := fun a : Fin 2 → ℝ => ![0, 0, a 0, a 1]
    let γ := fun a b : Fin 2 → ℝ => a 0 * b 0 + Real.sin θ ^ 2 * a 1 * b 1
    let pair := fun (s : ℝ) (a b : Pt 4) => ∑ i, ∑ j, gEF M 1 i j (x s) * a i * b j
    let A : ℝ := ∫ _ : Y, R^2 ∂μ
    let average := (∫ _ : Y, R * u 1 ∂μ) / (∫ _ : Y, R ∂μ)
    (u ε = 0 ∧ ρ 0 = ε * R ∧ ρ (u 1) = R ∧ ∀ i, k i = -(n i)) ∧
    (∀ w ∈ Icc ε 1,
      let s := u w
      ρ s = R * w ∧
      x s ∈ domEF ∧ pair s k k = 0 ∧ pair s n n = 0 ∧ pair s (ell s) n = -1 ∧
      HasDerivAt ρ 1 s ∧
      (∀ i, HasDerivAt (fun t => x t i) (k i) s ∧
        HasDerivAt (fun _ : ℝ => k i)
          (-(∑ j, ∑ l, christoffel (gEF M 1) (giEF M 1) i j l (x s) * k j * k l)) s) ∧
      (∀ a b : Fin 2 → ℝ,
        pair s k (screen a) = 0 ∧
        pair s (screen a) (screen b) = (ρ s)^2 * γ a b ∧
        HasDerivAt (fun t => pair t (screen a) (screen b) / (ρ t)^2) 0 s)) ∧
    u 1 = R * (∫ _w in ε..(1 : ℝ), (1 : ℝ)) ∧
    u 1 = (1 - ε) * R ∧ A = 4 * Real.pi * R^2 ∧
    average = u 1 ∧ average = (1 - ε) * Real.sqrt (A / (4 * Real.pi)) := by sorry
