-- Prove2me | Theorems.hex_4e.hex_ae.Thm_MFIrrev_Equilibrium_step_sum_tail_bound
-- name    : MFIrrev.Equilibrium.step_sum_tail_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T09:00:19.981471+00:00
-- url     : https://prove2.me/theorems/4eaed174-ed92-5a7c-b223-ca507a988005
-- title:
--   Exponential tail bound for Brownian step sums: $P(|S|\ge\varepsilon)\le 2e^{-\varepsilon^2/2\delta}+P(V>\delta)$
-- statement:
--   Work in the setting of Section 2 (Brownian motion $B$, regime chain $\varepsilon$, augmented filtration $\mathbb F$). Fix a horizon $t\ge0$, a level $n$, the dyadic grid $t_k=kt/2^n$ with mesh $h=t/2^n$, and increments $\Delta_k=B_{t_{k+1}}-B_{t_k}$. Let $c_k$ be $\mathcal F_{t_k}$-measurable random variables and $K\le 2^n$. Then for all $\varepsilon,\delta>0$ the martingale transform $S_K=\sum_{k<K}c_k\Delta_k$ with discrete quadratic variation $V_K=\sum_{k<K}c_k^2h$ satisfies the exponential tail bound
--
--   $$P\big(|S_K|\ge\varepsilon\big)\ \le\ 2\exp\Big(-\frac{\varepsilon^2}{2\delta}\Big)+P\big(V_K>\delta\big).$$
--
--   No integrability or boundedness of the $c_k$ is assumed. This Bernstein–Freedman (Lenglart-type) inequality is the tool that turns convergence in probability of the quadratic variations $\int(a^n-H)^2ds$ into convergence in probability of the stochastic sums $\int a^n\,dB$. It is used to identify the Itô integral $M_t=\int_0^t\sigma_{\varepsilon_s}dB_s$ of (2.4) along different dyadic grids and to truncate approximating integrands, which is what is needed to show that $\exp(qM-\frac{q^2}2\langle M\rangle)$ is a martingale (the density process of Girsanov's theorem in the proof of Proposition 4.1).
--
--   **Formalization Note** Probabilities are values of the measure $P$ in $[0,\infty]$. The grid point $t_k$ is written `(k : ℝ≥0) * t / 2 ^ n`.
-- source:
--   Exponential inequality for martingales: Freedman (1975), On tail probabilities for martingales, Ann. Probab. 3, Thm. 1.6; continuous-time form Revuz–Yor, Continuous Martingales and Brownian Motion, Exercise IV.3.16; used for the Itô integral (2.4) and Girsanov's theorem in Aïd–Basei–Ferrari, Mean-field equilibrium with irreversible investment and regime switching, Appendix A, proof of Proposition 4.1

import Mathlib
import Definitions.hex_09.hex_af.Def_MFIrrev_Equilibrium_Model
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace MFIrrev.Equilibrium
theorem step_sum_tail_bound (m : Params) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (S : Setting Ω) (hS : IsSetting m P S) (t : ℝ≥0) (n : ℕ) (c : ℕ → Ω → ℝ)
    (hc : ∀ k : ℕ, k < 2 ^ n → Measurable[S.ℱ ((k : ℝ≥0) * t / (2 : ℝ≥0) ^ n)] (c k))
    (K : ℕ) (hK : K ≤ 2 ^ n) (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
    P {ω | ε ≤ |∑ k ∈ Finset.range K, c k ω *
        (S.B (((k : ℝ≥0) + 1) * t / (2 : ℝ≥0) ^ n) ω - S.B ((k : ℝ≥0) * t / (2 : ℝ≥0) ^ n) ω)|}
      ≤ 2 * ENNReal.ofReal (Real.exp (-(ε ^ 2 / (2 * δ)))) +
        P {ω | δ < ∑ k ∈ Finset.range K, c k ω ^ 2 * ((t : ℝ) / 2 ^ n)} := by sorry
end MFIrrev.Equilibrium
