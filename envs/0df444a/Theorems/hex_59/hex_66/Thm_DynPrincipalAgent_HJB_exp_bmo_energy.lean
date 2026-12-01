-- Prove2me | Theorems.hex_59.hex_66.Thm_DynPrincipalAgent_HJB_exp_bmo_energy
-- name    : DynPrincipalAgent.HJB.exp_bmo_energy
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T02:53:05.07633+00:00
-- url     : https://prove2.me/theorems/5966ec11-fd33-5923-ba97-05f250cc92e0
-- title:
--   BMO energy under a BMO Girsanov change: $\mathbb E^{Q}\int_t^T|Z|^2<\infty$
-- statement:
--   Under the Girsanov measure of a BMO drift, a BMO integrand keeps finite energy.
--
--   Let $(\Omega,\mathcal F,P)$, $B$, $0\le t\le T$ and the filtration $\mathbb F^t$ be as in `exp_bmo_unit_mean`. Let $Z$ be $\mathbb F^t$-progressive with $\mathbb E^P[\int_0^T|Z_r\mathbf 1_{\{r\ge t\}}|^2dr]<\infty$. Suppose $Z$ is BMO on $[t,T]$ with constant $K$, i.e. $\mathbb E^P[\mathbf 1_A\int_s^T|Z_r|^2dr]\le K\,P(A)$ for $s\in[t,T]$ and $A\in\mathcal F^t_s$. Let $\alpha$ be a process with $|\alpha_r|\le K|Z_r|$ on $[t,T]$, and let $I$ be the Itô integral of $\alpha\mathbf 1_{[t,\infty)}$. Then
--   $$\mathbb E^P\Big[\exp\Big(I_T-I_t-\frac12\int_t^T|\alpha_r|^2dr\Big)\int_t^T|Z_r|^2\,dr\Big]<\infty ,$$
--   that is, $\mathbb E^{Q}\big[\int_t^T|Z_r|^2dr\big]<\infty$ for $dQ/dP=\exp(I_T-I_t-\frac12\int_t^T|\alpha_r|^2dr)$.
--
--   This is the invariance of BMO under a Girsanov change of measure with BMO drift (Kazamaki). It is part of the analysis behind (2.3)–(2.4) of the paper, which cites J. Zhang's BSDE book, Section 7.2. It supplies the integrability needed to show $\mathbb E^Q[\int_t^T Z\,dB^\alpha]=0$ in `girsanov_bmo_mean_zero`.
--
--   **Formalization Note** The left-hand side is a lower Lebesgue integral in $[0,\infty]$, and the time integral of $|Z|^2$ is a lower integral as well.
-- source:
--   Zhang–Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, p. 7, eqs. (2.1)–(2.4) and the remark after (2.3) (citing J. Zhang, Backward Stochastic Differential Equations, Springer 2017, Section 7.2; N. Kazamaki, Continuous Exponential Martingales and BMO, LNM 1579, Thm 2.3 and Thm 3.3).

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
theorem exp_bmo_energy {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω) (t T : ℝ≥0)
    (ht : t ≤ T) (Z α I : ℝ≥0 → Ω → ℝ) (K : ℝ)
    (hZ : ∀ s : ℝ≥0, t ≤ s → s ≤ T → ∀ A : Set Ω, MeasurableSet[S.filt t s] A →
      ∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) T, ‖Z r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P
        ≤ ENNReal.ofReal K * S.P A)
    (hZ2 : L2F (S.filt t) S.P T (startAt t Z))
    (hαZ : ∀ r : ℝ≥0, t ≤ r → r ≤ T → ∀ ω, |α r ω| ≤ K * |Z r ω|)
    (hI : IsItoIntegral (S.filt t) S.P T S.B (startAt t α) I) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp
      (I T ω - I t ω - (1 / 2) * ∫ r in Icc (t : ℝ) T, (α r.toNNReal ω) ^ 2)) *
      ∫⁻ r in Icc (t : ℝ) T, ‖Z r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P < ⊤ := by sorry
end DynPrincipalAgent.HJB
