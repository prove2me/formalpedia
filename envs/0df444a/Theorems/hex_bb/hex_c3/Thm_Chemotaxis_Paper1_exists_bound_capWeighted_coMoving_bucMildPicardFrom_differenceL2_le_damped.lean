-- Prove2me | Theorems.hex_bb.hex_c3.Thm_Chemotaxis_Paper1_exists_bound_capWeighted_coMoving_bucMildPicardFrom_differenceL2_le_damped
-- name    : Chemotaxis.Paper1.exists_bound_capWeighted_coMoving_bucMildPicardFrom_differenceL2_le_damped
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:13:16.721959+00:00
-- url     : https://prove2.me/theorems/bbc3ec59-33fb-5ba8-80d3-fc0bd1cf4a83
-- title:
--   Conditional capped-weight bound for co-moving mild Picard differences
-- statement:
--   Let $p=(m,\alpha,\gamma,\chi)$ be the real parameter tuple of the parabolic–elliptic chemotaxis system, with $m\ge1$, $\alpha\ge1$, and $\gamma\ge1$, and no further restriction on the chemotactic coefficient $\chi$. Let $M\ge0$ be the truncation level, $T\ge0$ the time horizon, $0\le\eta<1$ the exponential weight rate, $R\in\mathbb R$ the cap location, $c\in\mathbb R$ the frame speed, $B_0\ge0$ the initial norm bound, and $\lambda>0$ the damping rate. For a spatial coordinate $x\in\mathbb R$, let $w(x)=e^{2\eta x}/(1+e^{2\eta(x-R)})$ be the capped weight, and let $G=e^{(\eta^2+|c|\eta)T}$ be the finite-time growth factor. Let $C$ be the maximum of the regular and inverse-square-root coefficients in the capped mild kernel bound for $p,M,\eta,c,T$. This is a conditional estimate requiring $\rho=C(1/\lambda+\lambda^{-1/2}\Gamma(1/2))<1$, where $\Gamma$ is the Euler gamma function and $\rho$ is the mass of the exponentially damped kernel bound over the positive time axis.
--
--   Let $u_{0,1}$ and $u_{0,2}$ be bounded uniformly continuous real-valued initial profiles on $\mathbb R$. Let $W$ be a continuous trajectory on $[0,T]$ with values in the space of bounded uniformly continuous functions on $\mathbb R$, equipped with the supremum norm. Assume that $W$ is a fixed point of the globally truncated whole-line mild map with initial profile $u_{0,1}$. The mild map combines the heat evolution of the initial profile, the gradient Duhamel term multiplied by $-\chi$, and the value Duhamel term. Assume the initial difference $u_{0,2}-u_{0,1}$ is measurable, that $w(y)|u_{0,2}(y)-u_{0,1}(y)|^2$ is Lebesgue integrable in the spatial variable $y\in\mathbb R$, and that its integral is at most $B_0^2$. Let $U_n$ be the trajectory obtained by applying the mild map with initial profile $u_{0,2}$ exactly $n$ times to $W$, with $n=0$ corresponding to $W$ itself.
--
--   1. There exists a radius $B$ given by the formula below with $B\ge B_0$ and $B\ge0$.
--   2. For this same $B$, for every nonnegative integer $n$ and every time $t\in[0,T]$, there exists a real $Z\in L^2(\mathbb R)$ that agrees Lebesgue almost everywhere with the square-root-weighted trajectory difference in the coordinate $x+ct$ and satisfies the stated norm bound.
--   $$
--   \begin{gathered}
--   B=\frac{2GB_0}{1-\rho},\qquad B\ge B_0,\qquad B\ge0,\\
--   \forall n\in\{0,1,2,\ldots\}\quad \forall t\in[0,T]\quad \exists Z\in L^2(\mathbb R),\\
--   Z(x)=\sqrt{w(x)}\bigl(U_n(t)(x+ct)-W(t)(x+ct)\bigr)\quad\text{for Lebesgue-almost every }x\in\mathbb R,\\
--   \|Z\|_{L^2(\mathbb R)}\le B e^{\lambda t}.
--   \end{gathered}
--   $$
--   Here $U_n(t)$ and $W(t)$ are the respective profiles at time $t$, and the norm is the real Lebesgue $L^2$ norm on the whole line.
--
--   The estimate places every weighted Picard difference in a common $L^2$ ball of radius $B$ after multiplication by $e^{-\lambda t}$, uniformly in the iteration index and time.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularityDampedH0.lean, lines 351-670, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_68.hex_07.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityDampedH0
import Definitions.hex_b6.hex_47.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityPicard
import Definitions.hex_df.hex_7e.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityTime
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set Function
open scoped BoundedContinuousFunction Interval NNReal
open Chemotaxis

theorem Chemotaxis.Paper1.exists_bound_capWeighted_coMoving_bucMildPicardFrom_differenceL2_le_damped
    (p : CMParams) {M T eta R c B₀ lambda : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (heta : 0 ≤ eta)
    (heta_one : eta < 1) (hB₀ : 0 ≤ B₀) (hlambda : 0 < lambda)
    (hq : Chemotaxis.PDE.restartedKernelMassPositive
      (capMildKernelCommonConstant p M eta c T)
      (1 / 2 : ℝ) lambda < 1)
    (u₀₂ u₀₁ : WholeLineBUC) (W : WholeLineBUCTrajectory T)
    (hfixed : IsFixedPt (wholeLineCauchyBUCMildMap p hM hT u₀₁) W)
    (hdata_meas : Measurable (fun y : ℝ => u₀₂.1 y - u₀₁.1 y))
    (hdata_cap : Integrable (fun y : ℝ => capWeight eta R y *
      |u₀₂.1 y - u₀₁.1 y| ^ 2))
    (hdata_energy : (∫ y : ℝ, capWeight eta R y *
      |u₀₂.1 y - u₀₁.1 y| ^ 2) ≤ B₀ ^ 2) :
    ∃ B : ℝ,
      B = capMildDampedBallRadius p M T eta c B₀ lambda ∧
      B₀ ≤ B ∧ 0 ≤ B ∧
      ∀ n : ℕ, ∀ z : Set.Icc (0 : ℝ) T,
        ∃ Z : WholeLineRealL2,
          ((Z : ℝ → ℝ) =ᵐ[volume] fun x =>
            capWeightSqrt eta R x *
              ((wholeLineCauchyBUCMildPicardFrom p hM hT u₀₂ W n z).1
                  (x + c * z.1) -
                (W z).1 (x + c * z.1))) ∧
          ‖Z‖ ≤ B * Real.exp (lambda * z.1) := by sorry
