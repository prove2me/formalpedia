-- Prove2me | Theorems.hex_93.hex_a1.Thm_Chemotaxis_Paper1_wholeLineCauchyGlobal_uniformCoMovingLeftEquilibriumConvergence_chi_zero_natural
-- name    : Chemotaxis.Paper1.wholeLineCauchyGlobal_uniformCoMovingLeftEquilibriumConvergence_chi_zero_natural
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:29:12.403363+00:00
-- url     : https://prove2.me/theorems/93a11479-0c78-5dfa-82fe-982194b4a0b4
-- title:
--   Conditional uniform convergence to the left equilibrium at zero chemotactic sensitivity
-- statement:
--   Let $m,\alpha,\gamma\ge1$ be real exponents for chemotactic mobility, logistic damping, and signal production, respectively, and set the chemotactic sensitivity to $\chi=0$. Let $u_0$ be nonnegative, bounded, and uniformly continuous on $\mathbb R$. Assume there is a real $\delta_0>0$ such that $u_0(x)\ge\delta_0$ for all sufficiently negative $x$. Denote the density of the global whole-line Cauchy evolution from $u_0$ by $u(t,x)$, where $t$ is time and $x$ is laboratory position.
--
--   Let $c>0$ be a wave speed and let $U,V$ be the density and signal profiles on $\mathbb R$, with $U>0$ everywhere. With primes denoting spatial derivatives, the profiles satisfy $U''+cU'+U(1-U^\alpha)=0$ and $V''-V+U^\gamma=0$ everywhere and tend to $(1,1)$ at $-\infty$ and $(0,0)$ at $+\infty$. Let $\eta>0$ be a real weight exponent. Define the density perturbation in the moving frame by $w(t,z)=u(t,z+ct)-U(z)$ for a real moving coordinate $z$. For all sufficiently large $t$, assume that $e^{2\eta z}|w(t,z)|^2$ is integrable over $\mathbb R$. Assume that its integral tends to zero as $t\to+\infty$. Also assume an eventual spatial modulus uniform in time. Precisely, for every real tolerance $\rho>0$ there exist a real distance $d>0$ and then a real time threshold $S$ such that for all real $t,z,y$, where $z,y$ are moving coordinates, $t\ge S$ and $|z-y|<d$ imply $|w(t,z)-w(t,y)|<\rho$.
--
--   Under these additional assumptions, the conditional conclusion is that for every real tolerance $\varepsilon>0$ there exist a real spatial cutoff parameter $R$ and a real time threshold $T$ such that for every real time $t$ and moving coordinate $z$,
--
--   $$
--   t\ge T\ \text{and}\ z\le -R\quad\Longrightarrow\quad |u(t,z+ct)-1|<\varepsilon.
--   $$
--
--   The result gives uniform proximity to the density equilibrium $1$ on a moving left half-line at late times under the assumed weighted convergence and time-uniform spatial modulus.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularityChiZeroLeftEquilibriumNatural.lean, lines 74-290, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_42.hex_c8.Def_Chemotaxis_Paper1_WaveStabilityUpgrade
import Definitions.hex_d4.hex_92.Def_Chemotaxis_Paper1_WholeLineCauchyGlobalGluing
import Definitions.hex_38.hex_3f.Def_Chemotaxis_Paper1_WholeLineCauchyLeftTailTransfer
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper1
open Filter Topology Set Real
open Chemotaxis

theorem Chemotaxis.Paper1.wholeLineCauchyGlobal_uniformCoMovingLeftEquilibriumConvergence_chi_zero_natural
    (p : CMParams) (hchi : p.χ = 0)
    (u₀ : WholeLineBUC) (hu₀ : ∀ x, 0 ≤ u₀.1 x)
    (hleft : StrictlyPositiveAtLeft u₀.1)
    {c eta : ℝ} {U V : ℝ → ℝ}
    (heta : 0 < eta) (hTW : IsTravelingWave p c U V)
    (hweighted : CoMovingWeightedL2Convergence eta c
      (wholeLineCauchyGlobalU p u₀) U)
    (hmod : EventuallyUniformMovingFrameSpatialModulus 0
      (coMovingPath c (wholeLineCauchyGlobalU p u₀)) U) :
    UniformCoMovingLeftEquilibriumConvergence c
      (wholeLineCauchyGlobalU p u₀) := by sorry
