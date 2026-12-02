-- Prove2me | Theorems.hex_4d.hex_03.Thm_MFIrrev_Equilibrium_exp_mart_lintegral
-- name    : MFIrrev.Equilibrium.exp_mart_lintegral
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T14:33:52.036261+00:00
-- url     : https://prove2.me/theorems/4d0338ae-78a6-54e2-b0bc-01983d354e98
-- title:
--   $E[U\mathcal E^q_T]=E[U\mathcal E^q_u]$ for nonnegative $\mathcal F_u$-measurable $U$
-- statement:
--   Work in the setting of Section 2: $M_t=\int_0^t\sigma_{\varepsilon_s}dB_s$ and $\Sigma_t=\int_0^t\sigma^2_{\varepsilon_s}ds$. For $q\in\mathbb R$ let
--
--   $$\mathcal E^{q}_t=\exp\Big(qM_t-\frac{q^2}{2}\Sigma_t\Big)$$
--
--   be the stochastic exponential of $qM$. Let $0\le u\le T$, and let $U:\Omega\to[0,\infty]$ be $\mathcal F_u$-measurable. Then
--
--   $$E\big[U\,\mathcal E^{q}_T\big]=E\big[U\,\mathcal E^{q}_u\big],$$
--
--   with both sides allowed to be $+\infty$.
--
--   This is the change-of-measure identity behind the proof of the moment bound (A.1)–(A.4): with $q=2$, $\mathcal E^{2}_T=e^{2M_T-2\Sigma_T}$ is the density $d\hat P/dP$ used there, and the identity says that $\hat P$ and $P$ weight every nonnegative $\mathcal F_u$-measurable quantity in the same way after the factor $\mathcal E^{2}_u$ is accounted for. It extends the martingale property of $\mathcal E^{q}$ from indicators of $\mathcal F_u$-sets to arbitrary nonnegative, possibly non-integrable, $\mathcal F_u$-measurable weights.
--
--   **Formalization Note** The expectations are lower Lebesgue integrals of $[0,\infty]$-valued functions under $P$; `sigSqInt m S t` is $\Sigma_t$.
-- source:
--   Aïd–Basei–Ferrari, Mean-field equilibrium with irreversible investment and regime switching, Appendix A, proof of Proposition 4.1, change of measure dP^/dP = exp(-2∫σ²du + 2∫σ dB) after (A.1), p. 25

import Mathlib
import Definitions.hex_09.hex_af.Def_MFIrrev_Equilibrium_Model
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace MFIrrev.Equilibrium
theorem exp_mart_lintegral (m : Params)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (S : Setting Ω) (hS : IsSetting m P S)
    (q : ℝ) {u T : ℝ≥0} (huT : u ≤ T) (U : Ω → ℝ≥0∞) (hU : Measurable[S.ℱ u] U) :
    ∫⁻ ω, U ω * ENNReal.ofReal (Real.exp (q * S.M T ω - q ^ 2 / 2 * sigSqInt m S T ω)) ∂P =
      ∫⁻ ω, U ω * ENNReal.ofReal (Real.exp (q * S.M u ω - q ^ 2 / 2 * sigSqInt m S u ω)) ∂P := by
  sorry
end MFIrrev.Equilibrium
