-- Prove2me | Theorems.hex_a3.hex_ae.Thm_Chemotaxis_Paper1_correctedChemZeroCoefficient_time_modulus_le_windowConst
-- name    : Chemotaxis.Paper1.correctedChemZeroCoefficient_time_modulus_le_windowConst
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:37:18.558101+00:00
-- url     : https://prove2.me/theorems/a3ae7397-7de3-545b-86f4-362b536dc2ee
-- title:
--   Conditional time modulus for the corrected zeroth-order chemotaxis coefficient
-- statement:
--   Let $p=(m,\alpha,\gamma,\chi)$ consist of the real chemotactic flux exponent $m\ge1$, reaction exponent $\alpha\ge1$, signal production exponent $\gamma\ge1$, and chemotactic sensitivity $\chi$. Let $u(q,x)$ and $v(q,x)$ be real population and signal fields for real time $q$ and position $x\in\mathbb R$, and let $U$ be a real population profile on $\mathbb R$. Take nonnegative real constants $M$ and $H$, real times $s$ and $t$, and a real scale $d\in[0,1]$. For every $q$, assume that $u(q,\cdot)$ is continuous and bounded and that $v(q,\cdot)$ is the whole-line elliptic response to $u(q,\cdot)^\gamma$ with unit diffusion and unit decay. For every $q$ and $x$, require $0\le u(q,x)\le M$. For every $x$, require $0\le U(x)\le M$ and $|u(s,x)-u(t,x)|\le H d^{1/2}$.
--
--   Write $\mathcal A_a(q,x)$ for the population sensitivity coefficient of exponent $a$ associated with $u$ and $U$, evaluated at time $q$ and position $x$. The corrected coefficient before multiplication by $-\chi$ is $Z(q,x)=v(q,x)\mathcal A_m(q,x)-\mathcal A_{m+\gamma}(q,x)$. Let $L_\gamma(M)$ be the power-map Lipschitz coefficient on $[0,M]$ for exponent $\gamma$, and let $K_A$ be the prescribed population sensitivity time-window constant with parameters $p$, $M$, and $H$. Set $\theta=1/2$ when $m=1$ and $\theta=\min\{1,m-1\}/2$ otherwise. Under the stated assumptions, for every $x\in\mathbb R$,
--
--   $$
--   |Z(s,x)-Z(t,x)|\le\bigl[L_\gamma(M)H m M^{m-1}+M^\gamma K_A+(m+\gamma)(m+\gamma-1)M^{m+\gamma-2}H\bigr]d^\theta.
--   $$
--
--   This conditional estimate controls the time increment of the unscaled zeroth-order chemotaxis coefficient uniformly in space. It requires neither strict positivity of $U$ nor a bound on its logarithmic derivative.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularityForcingPowerHolderWindow.lean, lines 570-697, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_a5.hex_3a.Def_Chemotaxis_Paper1_Theorem12MeanCoefficients
import Definitions.hex_c1.hex_a4.Def_Chemotaxis_Paper1_TravelingWaveEstimatesBase
import Definitions.hex_6d.hex_4c.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityForcingPowerHolderNatural
import Definitions.hex_84.hex_d7.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityForcingPowerHolderWindow
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper1
open Filter MeasureTheory Real Set Topology
open Chemotaxis

theorem Chemotaxis.Paper1.correctedChemZeroCoefficient_time_modulus_le_windowConst
    (p : CMParams) {M Hu d s t : ℝ}
    {u v : ℝ → ℝ → ℝ} {U : ℝ → ℝ}
    (hM : 0 ≤ M) (hHu : 0 ≤ Hu) (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (huC : ∀ q, IsCUnifBdd (u q))
    (huM : ∀ q x, u q x ∈ Set.Icc (0 : ℝ) M)
    (hUM : ∀ x, U x ∈ Set.Icc (0 : ℝ) M)
    (hvEq : ∀ q, v q = frozenElliptic p (u q))
    (huHolder : ∀ x,
      |u s x - u t x| ≤ Hu * d ^ (1 / 2 : ℝ)) :
    ∀ x,
      |correctedChemZeroCoefficient p u v U s x -
          correctedChemZeroCoefficient p u v U t x| ≤
        correctedChemZeroTimeWindowConst p M Hu *
          d ^ forcingTimeExponent p := by sorry
