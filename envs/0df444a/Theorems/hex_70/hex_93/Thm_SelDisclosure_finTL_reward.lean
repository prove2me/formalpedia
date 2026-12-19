-- Prove2me | Theorems.hex_70.hex_93.Thm_SelDisclosure_finTL_reward
-- name    : SelDisclosure.finTL_reward
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:16:15.755987+00:00
-- url     : https://prove2.me/theorems/7093172f-adf0-575c-8154-da0ae9301ce0
-- title:
--   Truth-leaning rewards: $\rho(s)=\min\{\pi_s, v(s)\}$ in $\mathcal G_N$
-- statement:
--   Let $\mathcal G_N$ be the finite-data disclosure game with $N\ge1$ (types and messages are count vectors $c\in\mathcal T_N$ with $\sum_d c_d\le N$), where the number of observations has law $G_N$. Write
--
--   - $w_j(c)=\beta_0(\theta_j)\,G_N(|c|)\binom{|c|}{c}\prod_d f_j(d)^{c_d}$ for the joint probability of the state $\theta_j$ and the type $c$;
--   - $q_N(c)=\sum_j w_j(c)$ for the prior of type $c$;
--   - $v(c)=\sum_j w_j(c)\theta_j/q_N(c)$ for the value of type $c$, i.e. the receiver's posterior mean if he knew the type.
--
--   Let $(\sigma,\beta)$ be a truth-leaning equilibrium of $\mathcal G_N$, i.e. a limit of equilibria of perturbed games in which reporting the full dataset carries a small bonus and is made with a small commitment probability. Let $\rho(s)=\mathbb E_{\beta(\cdot\mid s)}[\theta]$ be the reward at message $s$, and $\pi_s=\max_{m\le s}\rho(m)$ the outcome of type $s$.
--
--   Then for every type $s$ with $q_N(s)>0$,
--
--   $$\rho(s)=\min\{\pi_s,\ v(s)\}.$$
--
--   Thus the reward to a full dataset never exceeds the value of the type that holds it. A type that is not imitated, and does not report its full dataset, has its full dataset interpreted at its own value.
--
--   This is the basic structural property of truth-leaning equilibria (Hart, Kremer and Perry 2017, Proposition 2, eq. (6)). It underlies the comparison of finite-data equilibria with the optimal mechanism, and hence the convergence of finite-data outcomes to the imitation-equilibrium outcome (Gao, Theorem 14).
--
--   **Formalization Note.** The outcome $\pi_s$ is `finTypeOutcome`. The truth-leaning equilibrium is `IsTruthLeaning`, the limit of perturbed equilibria (bonus $\varepsilon$, commitment probability $\kappa$); conditions (A0) and (P0) of HKP are not assumed but derived from the perturbations.
-- source:
--   Hart, Kremer, Perry, Evidence Games: Truth and Commitment, AER 107(3) 2017 (working paper Warwick TWERP 1091), Proposition 2 eq. (6), and eqs. (13)-(14) in the proof of Proposition 6; used for Gao, arXiv:2204.07191v3, Section 2.1 and Appendix E

import Mathlib
import Definitions.hex_9e.hex_6a.Def_SelDisclosure_IsTruthLeaning

namespace SelDisclosure

theorem finTL_reward {J : ℕ} {D : Type*} [Fintype D] [DecidableEq D] (G : Game J D) (N : ℕ)
    (hN : 1 ≤ N) (GN : ℕ → ℝ) (hGN : IsDataCountLaw N GN)
    (σ : (D → ℕ) → (D → ℕ) → ℝ) (β : (D → ℕ) → Fin J → ℝ)
    (hTL : IsTruthLeaning G N GN σ β) (s : D → ℕ) (hs : s ∈ countTypes D N)
    (hq : 0 < finPrior G GN s) :
    postMean G β s = min (finTypeOutcome G N β s)
      ((∑ j, finWeight G GN s j * G.θ j) / finPrior G GN s) := by sorry

end SelDisclosure
