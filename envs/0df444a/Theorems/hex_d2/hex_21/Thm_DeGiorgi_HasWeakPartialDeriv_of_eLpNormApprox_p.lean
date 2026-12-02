-- Prove2me | Theorems.hex_d2.hex_21.Thm_DeGiorgi_HasWeakPartialDeriv_of_eLpNormApprox_p
-- name    : DeGiorgi.HasWeakPartialDeriv.of_eLpNormApprox_p
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:36:19.495381+00:00
-- url     : https://prove2.me/theorems/d2213840-81b4-5192-8a3a-f12aecf03752
-- title:
--   Has Weak Partial Deriv: of e Lp Norm Approx p
-- statement:
--   `L^p`-closure of weak partial derivatives on an open set, for `1 < p < ∞`.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/SobolevSpace/WeakDerivatives.lean#L309-L409
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/SobolevSpace/WeakDerivatives.lean#L309-L409

import Definitions.hex_11.hex_84.Def_DeGiorgi_Foundations
import Definitions.hex_b7.hex_19.Def_DeGiorgi_WholeSpaceSobolev
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Definitions.hex_0e.hex_8c.Def_DeGiorgi_SobolevSpace_WeakDerivatives
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal Convolution Pointwise
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
omit [NeZero d]

theorem DeGiorgi.HasWeakPartialDeriv.of_eLpNormApprox_p
    {Ω : Set E} (hΩ : IsOpen Ω)
    {p : ℝ} (hp : 1 < p)
    {i : Fin d} {f g : E → ℝ} {ψ : ℕ → E → ℝ} {gψ : ℕ → E → ℝ}
    (hf_memLp : MemLp f (ENNReal.ofReal p) (volume.restrict Ω))
    (hg_memLp : MemLp g (ENNReal.ofReal p) (volume.restrict Ω))
    (hψ_wd : ∀ n, HasWeakPartialDeriv i (gψ n) (ψ n) Ω)
    (hψ_fun_memLp : ∀ n, MemLp (fun x => ψ n x - f x) (ENNReal.ofReal p) (volume.restrict Ω))
    (hψ_fun :
      Tendsto (fun n => eLpNorm (fun x => ψ n x - f x) (ENNReal.ofReal p) (volume.restrict Ω))
        atTop (nhds 0))
    (hψ_grad_memLp : ∀ n, MemLp (fun x => gψ n x - g x) (ENNReal.ofReal p) (volume.restrict Ω))
    (hψ_grad :
      Tendsto (fun n => eLpNorm (fun x => gψ n x - g x) (ENNReal.ofReal p) (volume.restrict Ω))
        atTop (nhds 0)) :
    HasWeakPartialDeriv i g f Ω := by sorry
