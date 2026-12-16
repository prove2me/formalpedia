-- Prove2me | Theorems.hex_57.hex_01.Thm_Chemotaxis_Paper1_wholeLineTranslatedProfileTrajectoryFrom_isFixedPt
-- name    : Chemotaxis.Paper1.wholeLineTranslatedProfileTrajectoryFrom_isFixedPt
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:00:19.718023+00:00
-- url     : https://prove2.me/theorems/5701e2fa-4e97-5fd2-8393-46c497a83838
-- title:
--   Conditional fixed point for a translated profile in the whole-line mild formulation
-- statement:
--   Let $m,\alpha,\gamma\ge 1$ be real exponents for the chemotactic flux, logistic reaction, and elliptic source, respectively, and let $\chi\in\mathbb R$ be the chemotactic sensitivity. Let $M\ge 0$ be the profile bound and $T\ge 0$ the time horizon. Suppose $U$ is a uniformly continuous real-valued profile on $\mathbb R$ with $0\le U(x)\le M$ for every $x\in\mathbb R$. Let $c\in\mathbb R$ be the translation speed and $a\in\mathbb R$ the initial translation parameter. Space is the entire real line, with no spatial boundary conditions.
--
--   For a bounded uniformly continuous input $f$, let $S_r f$ denote the whole-line heat evolution at time $r\ge 0$ with generator $\partial_{xx}-1$, where $\partial_{xx}$ is the second spatial derivative. Write $S_r^c f(x)=(S_r f)(x+cr)$ and $G_r^c f(x)=(\partial_x S_r f)(x+cr)$ for $r>0$, where $\partial_x$ is the first spatial derivative. Let $V$ be the bounded elliptic resolvent satisfying $V-V''=U^\gamma$, with primes denoting spatial derivatives. Set $F(x)=U(x)^mV'(x)$ and $R(x)=U(x)+U(x)(1-U(x)^\alpha)$, the chemotactic flux and the reaction source shifted to match the heat generator. Assume that for every $t>0$ and every $x\in\mathbb R$ the stationary integral identity holds
--   $$
--   U(x)=S_t^cU(x)-\chi\int_0^t G_r^cF(x)\,dr+\int_0^t S_r^cR(x)\,dr.
--   $$
--   Here $r$ is the integration time, and the stationary identity is not restricted to $t\le T$.
--
--   Define the initial datum $u_0(x)=U(x-ca)$ and the trajectory $W(t)(x)=U(x-c(a+t))$ for $t\in[0,T]$ and $x\in\mathbb R$. Let $\mathcal M$ denote the whole-line mild map with initial datum $u_0$ and global truncation parameter $M$. It acts on continuous trajectories on $[0,T]$ with values in the bounded uniformly continuous functions on $\mathbb R$, equipped with the supremum norm. The map sums the shifted heat evolution of $u_0$, the time convolution of the spatial heat derivative with the truncated flux multiplied by $-\chi$, and the time convolution of the heat evolution with the truncated shifted reaction. The conditional conclusion is
--   $$
--   \mathcal M(W)=W.
--   $$
--
--   The result converts the stationary moving-frame integral identity into a fixed point of the whole-line Cauchy mild map for the prescribed translated initial datum.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularityWaveTrajectory.lean, lines 159-326, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_93.hex_ca.Def_Chemotaxis_Paper1_WholeLineCauchyBUCFixedPoint
import Definitions.hex_38.hex_12.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityConjugation
import Definitions.hex_0d.hex_2e.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityWaveTrajectory
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set Function
open scoped BoundedContinuousFunction Interval NNReal
open Chemotaxis

theorem Chemotaxis.Paper1.wholeLineTranslatedProfileTrajectoryFrom_isFixedPt
    (p : CMParams) {M T : ℝ} (hM : 0 ≤ M) (hT : 0 ≤ T)
    (U : ℝ → ℝ) (hUunif : UniformContinuous U)
    (hUIcc : ∀ x, U x ∈ Set.Icc (0 : ℝ) M) (c a : ℝ)
    (hstationary : ∀ {t : ℝ}, 0 < t → ∀ x,
      U x = movingFrameHeatOp c t U x +
        (-p.χ) * (∫ r in (0 : ℝ)..t,
          movingFrameHeatGradOp c r
            (wholeLineChemotaxisFlux p U) x) +
        ∫ r in (0 : ℝ)..t,
          movingFrameHeatOp c r
            (wholeLineCauchyShiftedReaction p U) x) :
    let hUM : ∀ x, |U x| ≤ M := fun x => by
      rw [abs_of_nonneg (hUIcc x).1]
      exact (hUIcc x).2
    let u₀ := wholeLineTranslatedProfileBUC U hUunif M hUM c a
    let W := wholeLineTranslatedProfileTrajectoryFrom hT U hUunif M hUM c a
    IsFixedPt (wholeLineCauchyBUCMildMap p hM hT u₀) W := by sorry
