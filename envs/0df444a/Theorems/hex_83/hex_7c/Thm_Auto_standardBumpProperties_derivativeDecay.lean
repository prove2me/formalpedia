-- Prove2me | Theorems.hex_83.hex_7c.Thm_Auto_standardBumpProperties_derivativeDecay
-- name    : Auto.standardBumpProperties_derivativeDecay
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T02:49:22.965181+00:00
-- url     : https://prove2.me/theorems/837cad66-f61c-5624-81cd-4ff37edb418b
-- title:
--   Auto: standard Bump Properties derivative Decay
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
--   See also `Auto.standardBumpProperties`,
--   `Auto.standardBumpProperties_l1Convergence`,
--   `Auto.standardBumpProperties_linfConvergence`,
--   `Auto.standardBumpProperties_schwartz`,
--   `Auto.standardBumpProperties_fourierShape`,
--   `Auto.standardBumpProperties_fourierDerivativeEstimate`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L5837-L5855
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L5837-L5855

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

theorem Auto.standardBumpProperties_derivativeDecay (m N : ℕ) (x : ℝ) :
    ‖iteratedDeriv m (fun y : ℝ => (standardBump y : ℂ)) x‖ ≤
      C_standardBumpProperties m N * bracketBump x ^ N := by sorry
