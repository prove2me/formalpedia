-- Prove2me | Theorems.hex_64.hex_c0.Thm_BauerleRiederMDP_PartialObs_returnLaw_eq_filteredLaw
-- name    : BauerleRiederMDP.PartialObs.returnLaw_eq_filteredLaw
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T08:12:40.19895+00:00
-- url     : https://prove2.me/theorems/64c0f58e-72d6-5e3f-9fb4-cd1efdfbf7f8
-- title:
--   Filter property: the market law of the returns equals their law in the filtered model
-- statement:
--   Let $(R_n,Y_n)$ be the hidden-Markov market of Chapter 6. Given $Y_n=y$, the next relative risk $R_{n+1}$ and the next hidden state $Y_{n+1}$ are independent, with laws $Q^R(\cdot\mid y)$ and $Q^Y(\cdot\mid y)$. These laws have densities $q^R(z\mid y)$ and $q^Y(y'\mid y)$ with respect to $\sigma$-finite measures $\lambda$ and $\nu$, and $Y_0\sim\rho$. Let $\Phi(\rho,z)$ be the Bayes operator, and let $\mu_0=\rho$, $\mu_{k+1}=\Phi(\mu_k,z_{k+1})$ be the filter.
--
--   For every $n$, the law of the observed return path $(R_1,\dots,R_n)$ coincides with the law of the path $(z_1,\dots,z_n)$ in the filtered model:
--
--   $$\mathcal L_\rho(R_1,\dots,R_n)=\mathcal L^{\mathrm{filt}}_\rho(z_1,\dots,z_n).$$
--
--   In the filtered model, $z_{k+1}$ is drawn from the predictive law $\int Q^R(\cdot\mid y)\,\mu_k(dy)$. On the market side, the law of the return path is the marginal of the joint law of returns and hidden state.
--
--   This is the filter property behind the reduction of the partially observed portfolio problem to the filtered Markov Decision Model: conditionally on $R_1,\dots,R_k$ the hidden state has law $\mu_k$, so the next return has the predictive law.
--
--   **Formalization Note.** Return paths are 0-indexed vectors. The market-side law is `returnLaw` and the filtered law is `filteredLaw`. The Bayes operator returns $\rho$ on the null set where its normalizing constant is $0$ or $\infty$.
-- source:
--   Bäuerle & Rieder, Markov Decision Processes with Applications to Finance (2011), §5.2 eqs. (5.3)–(5.6), pp.151–154, and §5.3 (Definition 5.3.1 and the reduction Theorem 5.3.2, pp.157–159), specialized to the model (6.1) of Chapter 6, p.175

import Mathlib
import Definitions.hex_2a.hex_39.Def_BauerleRiederMDP_PartialObs_Market_returnLaw
import Definitions.hex_88.hex_88.Def_BauerleRiederMDP_PartialObs_Market_filteredLaw

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace BauerleRiederMDP.PartialObs

theorem returnLaw_eq_filteredLaw {EY : Type*} [MeasurableSpace EY] {d : ℕ} (M : Market EY d)
    (ρ : ProbabilityMeasure EY) (n : ℕ) : M.returnLaw ρ n = M.filteredLaw ρ n := by sorry

end BauerleRiederMDP.PartialObs
