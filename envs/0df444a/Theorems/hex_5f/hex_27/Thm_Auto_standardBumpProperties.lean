-- Prove2me | Theorems.hex_5f.hex_27.Thm_Auto_standardBumpProperties
-- name    : Auto.standardBumpProperties
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:18:54.93313+00:00
-- url     : https://prove2.me/theorems/5f27660b-b09f-4dec-bc99-9ee9f9cdda12
-- title:
--   Auto: standard Bump Properties
-- statement:
--   **Proposition (standard bump).**
--
--   The limit $\lim_{l\to \infty} \Phi_l$ exists in $L^\infty$  and $L^1$ sense and is a Schwartz
--   function $\Phi$
--   whose Fourier transform takes values in $[0,1]$, is supported in $[-1,1]$, and constant $1$
--   on $[-1/2,1/2]$.
--
--   It satisfies for every $m,N\in\mathbb{N}$ and every $x\in\mathbb{R}$,
--
--   $$
--       \|  (\widehat{\Phi^{(m)}})^{(N)}  \|_\infty \le \tilde{C}_{\text{standard bump},m,N}
--   $$
--
--   and
--
--   $$
--   |\Phi^{(m)}(x)| \le C_{\text{standard bump},m,N} \langle x\rangle^N,
--   $$
--
--   where $\tilde{C}_{\text{standard bump},m,N}=2^{4m + 2N^2 + 5N}$ and $C_{\text{standard
--   bump},m,N}=2^{4m+2N^2+6N+2}.$
--
--   See also `Auto.standardBumpProperties_l1Convergence`,
--   `Auto.standardBumpProperties_linfConvergence`,
--   `Auto.standardBumpProperties_schwartz`,
--   `Auto.standardBumpProperties_fourierShape`,
--   `Auto.standardBumpProperties_fourierDerivativeEstimate`,
--   `Auto.standardBumpProperties_derivativeDecay`,
--   `Auto.standardBumpProperties`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L5888-L5916
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L5888-L5916

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section

theorem Auto.standardBumpProperties :
    Tendsto (fun n : ℕ => eLpNorm (standardBumpFinite n - standardBump) 1 volume)
      atTop (nhds 0) ∧
    Tendsto (fun n : ℕ => eLpNorm (standardBumpFinite n - standardBump) ⊤ volume)
      atTop (nhds 0) ∧
    (∃ Phi : SchwartzMap ℝ ℂ, ∀ x : ℝ, Phi x = (standardBump x : ℂ)) ∧
    (∀ ξ : ℝ, ∃ r : ℝ, r ∈ Set.Icc (0 : ℝ) 1 ∧
      FourierTransform.fourier (fun x : ℝ => (standardBump x : ℂ)) ξ = r) ∧
    Function.support (FourierTransform.fourier (fun x : ℝ => (standardBump x : ℂ))) ⊆
      Set.Icc (-1 : ℝ) 1 ∧
    (∀ ξ ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2),
      FourierTransform.fourier (fun x : ℝ => (standardBump x : ℂ)) ξ = 1) ∧
    (∀ m N : ℕ, eLpNorm (iteratedDeriv N
      (fun ξ : ℝ => (2 * Real.pi * Complex.I * (ξ : ℂ)) ^ m *
        FourierTransform.fourier (fun x : ℝ => (standardBump x : ℂ)) ξ)) ⊤ volume ≤
      ENNReal.ofReal (C_standardBumpPropertiesTilde m N)) ∧
    ∀ m N : ℕ, ∀ x : ℝ,
      ‖iteratedDeriv m (fun y : ℝ => (standardBump y : ℂ)) x‖ ≤
        C_standardBumpProperties m N * bracketBump x ^ N := by sorry
