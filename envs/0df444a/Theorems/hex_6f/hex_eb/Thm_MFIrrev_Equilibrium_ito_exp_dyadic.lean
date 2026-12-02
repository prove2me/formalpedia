-- Prove2me | Theorems.hex_6f.hex_eb.Thm_MFIrrev_Equilibrium_ito_exp_dyadic
-- name    : MFIrrev.Equilibrium.ito_exp_dyadic
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T09:06:52.243856+00:00
-- url     : https://prove2.me/theorems/6febc400-9deb-5578-abe7-0af9386552ac
-- title:
--   Second moment and dyadic martingale identity for $\exp(qM-\tfrac{q^2}{2}\langle M\rangle)$
-- statement:
--   Work in the setting of Section 2: Brownian motion $B$, independent regime chain $\varepsilon$, augmented filtration $\mathbb F$, the Itô integral $M_t=\int_0^t\sigma_{\varepsilon_s}dB_s$ of (2.4) and its quadratic variation $\langle M\rangle_t=\int_0^t\sigma^2_{\varepsilon_s}ds$. For $q\in\mathbb R$ let $\mathcal E_t=\exp\big(qM_t-\frac{q^2}2\langle M\rangle_t\big)$ and $\bar\sigma^2=\max(\sigma_1^2,\sigma_2^2)$. Then for every $t\ge0$:
--
--   1. (second moment) $$E\big[\mathcal E_t^{\,2}\big]\le e^{q^2\bar\sigma^2t};$$
--   2. (martingale identity at dyadic times) for every dyadic time $s=jt/2^k$ with $0\le j\le 2^k$ and every event $A\in\mathcal F_s$, $$\int_A\mathcal E_t\,dP=\int_A\mathcal E_s\,dP .$$
--
--   Together with continuity of paths this gives that $\mathcal E$ is an $\mathbb F$-martingale (the stochastic exponential of $qM$), which is Girsanov's density process in the proof of Proposition 4.1 (case $q=2$) and yields Dynkin's formula for power functions of the capacity process (4.14).
--
--   **Formalization Note** The second moment is stated as a lower Lebesgue integral. The dyadic time is `(j : ℝ≥0) * t / 2 ^ k`; `sigSqInt m S t ω` is $\langle M\rangle_t(\omega)$. The Itô integral is characterized only through the platform relation `EthierKurtz.HasBrownianItoIntegral` (convergence in probability of dyadic step sums), so the statement is proved by passing to the limit in the discrete exponential martingales.
-- source:
--   Aïd–Basei–Ferrari, Mean-field equilibrium with irreversible investment and regime switching, Appendix A, proof of Proposition 4.1 (Girsanov density dP̂/dP = e^{2∫σ dB − 2∫σ² du}); stochastic exponential of a bounded integrand, e.g. Revuz–Yor, Continuous Martingales and Brownian Motion, Prop. VIII.1.15 (Novikov) and Karatzas–Shreve, Cor. 3.5.13

import Mathlib
import Definitions.hex_91.hex_99.Def_MFIrrev_Equilibrium_StoppingProblem
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace MFIrrev.Equilibrium
theorem ito_exp_dyadic (m : Params)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (S : Setting Ω) (hS : IsSetting m P S)
    (q : ℝ) (t : ℝ≥0) (k j : ℕ) (hj : j ≤ 2 ^ k) (A : Set Ω)
    (hA : MeasurableSet[S.ℱ ((j : ℝ≥0) * t / (2 : ℝ≥0) ^ k)] A) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (q * S.M t ω - q ^ 2 / 2 * sigSqInt m S t ω) ^ 2) ∂P ≤
      ENNReal.ofReal (Real.exp (q ^ 2 * max (m.σ 0 ^ 2) (m.σ 1 ^ 2) * t)) ∧
    ∫ ω in A, Real.exp (q * S.M t ω - q ^ 2 / 2 * sigSqInt m S t ω) ∂P =
      ∫ ω in A, Real.exp (q * S.M ((j : ℝ≥0) * t / (2 : ℝ≥0) ^ k) ω
        - q ^ 2 / 2 * sigSqInt m S ((j : ℝ≥0) * t / (2 : ℝ≥0) ^ k) ω) ∂P := by sorry
end MFIrrev.Equilibrium
