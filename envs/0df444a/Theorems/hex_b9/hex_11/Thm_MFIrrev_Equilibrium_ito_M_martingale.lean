-- Prove2me | Theorems.hex_b9.hex_11.Thm_MFIrrev_Equilibrium_ito_M_martingale
-- name    : MFIrrev.Equilibrium.ito_M_martingale
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T15:16:22.714073+00:00
-- url     : https://prove2.me/theorems/b91159a5-f801-5698-83ee-52b6150ebbfc
-- title:
--   $M_t=\int_0^t\sigma_{\varepsilon}dB$ and $M_t^2-\int_0^t\sigma_{\varepsilon}^2ds$ are martingales
-- statement:
--   Work in the setting of Section 2: $B$ is a Brownian motion, $\varepsilon$ the two-state regime chain, $\mathbb F$ the augmented filtration they generate, and
--
--   $$M_t=\int_0^t\sigma_{\varepsilon_s}\,dB_s,\qquad \langle M\rangle_t=\int_0^t\sigma^2_{\varepsilon_s}\,ds,\qquad t\ge0,$$
--
--   the stochastic integral appearing in the capacity dynamics (2.4) and its quadratic variation. Then both
--
--   $$\big(M_t\big)_{t\ge0}\qquad\text{and}\qquad\big(M_t^2-\langle M\rangle_t\big)_{t\ge0}$$
--
--   are $\mathbb F$-martingales under $P$. In particular $E[M_t-M_s\mid\mathcal F_s]=0$ and $E[(M_t-M_s)^2\mid\mathcal F_s]=E[\langle M\rangle_t-\langle M\rangle_s\mid\mathcal F_s]$ for $s\le t$.
--
--   These are the first- and second-order conditional moment identities of the noise driving $X^I$. They are what makes the stochastic-integral term vanish in expectation when Itô–Meyer's formula is applied to $e^{-\rho t}w(X^I_t,\varepsilon_t)$ in the proof of the verification theorem, leading to (A.9).
--
--   **Formalization Note** `Martingale f ℱ P` is Mathlib's notion: $f$ is adapted and $E[f_t\mid\mathcal F_s]=f_s$ almost surely for $s\le t$, which includes integrability of every $f_t$. The quadratic variation is `sigSqInt m S t ω`.
-- source:
--   Aïd–Basei–Ferrari, Mean-field equilibrium with irreversible investment and regime switching, Section 2, eq. (2.4) (the stochastic integral of σ_ε against B) and Appendix A, proof of Proposition 4.1, verification theorem, application of Itô–Meyer's formula leading to (A.9), pp. 26–27

import Mathlib
import Definitions.hex_09.hex_af.Def_MFIrrev_Equilibrium_Model
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace MFIrrev.Equilibrium
theorem ito_M_martingale (m : Params)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (S : Setting Ω) (hS : IsSetting m P S) :
    Martingale S.M S.ℱ P ∧ Martingale (fun t ω => S.M t ω ^ 2 - sigSqInt m S t ω) S.ℱ P := by sorry
end MFIrrev.Equilibrium
