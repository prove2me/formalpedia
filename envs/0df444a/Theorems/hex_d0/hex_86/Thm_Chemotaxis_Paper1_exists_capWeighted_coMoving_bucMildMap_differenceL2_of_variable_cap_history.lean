-- Prove2me | Theorems.hex_d0.hex_86.Thm_Chemotaxis_Paper1_exists_capWeighted_coMoving_bucMildMap_differenceL2_of_variable_cap_history
-- name    : Chemotaxis.Paper1.exists_capWeighted_coMoving_bucMildMap_differenceL2_of_variable_cap_history
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:00:07.705215+00:00
-- url     : https://prove2.me/theorems/d0861c1f-cf02-5058-9629-c79982fc4fba
-- title:
--   Conditional weighted Volterra estimate for differences of co-moving mild maps
-- statement:
--   Let $m,\alpha,\gamma\ge1$ be the chemotactic mobility, logistic reaction and signal production exponents, respectively, and let $\chi\in\mathbb R$ be the chemotactic sensitivity. Work on the whole line with no finite spatial boundary. Let $M\ge0$ be the truncation level, $T\ge0$ the time horizon, $c\in\mathbb R$ the frame speed, $0\le\eta<1$ the weight exponent and $R\in\mathbb R$ the cap location. Write $W(x)=e^{2\eta x}/(1+e^{2\eta(x-R)})$. For $j=1,2$, let $u_{0,j}$ be bounded and uniformly continuous on $\mathbb R$ and let $U_j$ be a continuous trajectory on $[0,T]$ with values in that space. Extend each trajectory to all real times by its endpoint values. Let $v_j$ be the output of the globally truncated Cauchy mild map applied to $u_{0,j}$ and $U_j$. This map adds the homogeneous heat evolution, the gradient Duhamel term for the truncated chemotactic flux multiplied by $-\chi$, and the value Duhamel term for the truncated shifted reaction.
--
--   This estimate is conditional on the following data and history bounds at a time $z\in[0,T]$ with $z>0$. Let $B_0,B\ge0$. Assume that $d_0=u_{0,2}-u_{0,1}$ is measurable, that $W|d_0|^2$ is integrable and that its integral over $\mathbb R$ is at most $B_0^2$. Let $r\colon\mathbb R\to\mathbb R$ be a scalar history bound, nonnegative for every $s<z$ and on all of $[0,z]$. Both $r(s)$ and $(z-s)^{-1/2}r(s)$ are interval integrable from $0$ to $z$. For every real $s<z$, the weighted squared difference $W(x)|U_2(s)(x+cs)-U_1(s)(x+cs)|^2$ is integrable over $\mathbb R$ and has integral at most $r(s)^2$. For every $s\in[0,z)$, also assume $r(s)\le B$.
--
--   Set $G=e^{(\eta^2+|c|\eta)T}$, the common growth bound for the two exponential tilts. Let $L$ be the logistic reaction Lipschitz coefficient at truncation level $M$ and $S$ the squared operator bound for cap-weighted chemotaxis at that level and weight exponent. The regular and singular kernel coefficients are $K_0=2G(1+L)+2G\eta\sqrt S$ and $K_{1/2}=2G\frac{2}{\sqrt{4\pi}}\sqrt S$, where $\pi$ is the circle constant. There is a real $Z\in L^2(\mathbb R)$ with the following properties.
--
--   1. Its representative agrees Lebesgue almost everywhere with the weighted co-moving output difference.
--   $$
--   Z(x)=\sqrt{W(x)}\bigl(v_2(z)(x+cz)-v_1(z)(x+cz)\bigr)\qquad\text{for almost every }x\in\mathbb R.
--   $$
--   2. Its Lebesgue $L^2$ norm satisfies
--   $$
--   \|Z\|_{L^2(\mathbb R)}\le 2GB_0+\int_0^z\bigl(K_0+K_{1/2}(z-s)^{-1/2}\bigr)r(s)\,ds.
--   $$
--
--   The estimate transfers control of the initial difference and the preceding trajectory differences to the weighted mild-map output at the specified time. It does not require the input trajectories to be fixed points.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularityDampedH0.lean, lines 177-347, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_93.hex_ca.Def_Chemotaxis_Paper1_WholeLineCauchyBUCFixedPoint
import Definitions.hex_7d.hex_e6.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityMild
import Definitions.hex_df.hex_7e.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityTime
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set Function
open scoped BoundedContinuousFunction Interval NNReal
open Chemotaxis

theorem Chemotaxis.Paper1.exists_capWeighted_coMoving_bucMildMap_differenceL2_of_variable_cap_history
    (p : CMParams) {M T eta R c B₀ B : ℝ} {r : ℝ → ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (heta : 0 ≤ eta)
    (heta_one : eta < 1) (hB₀ : 0 ≤ B₀) (hB : 0 ≤ B)
    (u₀₂ u₀₁ : WholeLineBUC) (U₂ U₁ : WholeLineBUCTrajectory T)
    (z : Set.Icc (0 : ℝ) T) (hz : 0 < z.1)
    (hdata_meas : Measurable (fun y : ℝ => u₀₂.1 y - u₀₁.1 y))
    (hdata_cap : Integrable (fun y : ℝ => capWeight eta R y *
      |u₀₂.1 y - u₀₁.1 y| ^ 2))
    (hdata_energy : (∫ y : ℝ, capWeight eta R y *
      |u₀₂.1 y - u₀₁.1 y| ^ 2) ≤ B₀ ^ 2)
    (hr : ∀ s, s < z.1 → 0 ≤ r s)
    (hr_closed : ∀ s ∈ Set.Icc (0 : ℝ) z.1, 0 ≤ r s)
    (hr_int : IntervalIntegrable r volume 0 z.1)
    (hkr_int : IntervalIntegrable
      (fun s : ℝ => (z.1 - s) ^ (-(1 / 2 : ℝ)) * r s)
      volume 0 z.1)
    (hclose : ∀ s, s < z.1 → Integrable (fun x => capWeight eta R x *
      |(wholeLineBUCTrajectoryExtend hT U₂ s).1 (x + c * s) -
        (wholeLineBUCTrajectoryExtend hT U₁ s).1 (x + c * s)| ^ 2))
    (henergy : ∀ s, s < z.1 → (∫ x : ℝ, capWeight eta R x *
      |(wholeLineBUCTrajectoryExtend hT U₂ s).1 (x + c * s) -
        (wholeLineBUCTrajectoryExtend hT U₁ s).1 (x + c * s)| ^ 2) ≤
          (r s) ^ 2)
    (hrB : ∀ s ∈ Set.Icc (0 : ℝ) z.1, s < z.1 → r s ≤ B) :
    ∃ Z : WholeLineRealL2,
      ((Z : ℝ → ℝ) =ᵐ[volume] fun x =>
        capWeightSqrt eta R x *
          ((wholeLineCauchyBUCMildMap p hM hT u₀₂ U₂ z).1
              (x + c * z.1) -
            (wholeLineCauchyBUCMildMap p hM hT u₀₁ U₁ z).1
              (x + c * z.1))) ∧
      ‖Z‖ ≤ 2 * capMildGrowthBound eta c T * B₀ +
        ∫ s in (0 : ℝ)..z.1,
          (capMildKernelConstant p M eta c T +
            capMildKernelInvSqrtConstant p M eta c T *
              (z.1 - s) ^ (-(1 / 2 : ℝ))) * r s := by sorry
