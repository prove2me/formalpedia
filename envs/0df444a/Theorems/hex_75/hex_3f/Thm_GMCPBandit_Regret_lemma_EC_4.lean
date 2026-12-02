-- Prove2me | Theorems.hex_75.hex_3f.Thm_GMCPBandit_Regret_lemma_EC_4
-- name    : GMCPBandit.Regret.lemma_EC_4
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T06:38:54.724719+00:00
-- url     : https://prove2.me/theorems/753fc7fd-486a-541b-b6d3-d5a87a2e785a
-- title:
--   Lemma EC.4: the restricted eigenvalue condition survives an entrywise perturbation of size $\kappa_0/(32|S|)$
-- statement:
--   Let $S\subseteq\{1,\dots,d\}$, $\kappa_0>0$, and let $\Sigma,\hat\Sigma$ be real $d\times d$ matrices. Call $\mathcal U=\{u\in\mathbb R^d:\|u_{S^c}\|_1\le3\|u_S\|_1\}$ the restricted cone. Suppose that
--   1. $\|u_S\|_1^2\le\dfrac{|S|}{\kappa_0}\,u^\top\Sigma u$ for every $u\in\mathcal U$, and
--   2. $\max_{i,j}|\hat\Sigma_{ij}-\Sigma_{ij}|\le\dfrac{\kappa_0}{32|S|}$.
--
--   Then for every $u\in\mathcal U$,
--   $$\|u_S\|_1^2\le\frac{|S|}{\kappa_0/2}\,u^\top\hat\Sigma u .$$
--
--   In the paper $\Sigma=\mathbb E[z_jz_j^\top]$ is a population second-moment matrix and $\hat\Sigma=\frac1n\sum_j z_jz_j^\top$ its empirical version, so the lemma transfers the restricted eigenvalue condition A.4 from the population Hessian to the sample Hessian once the entrywise deviation is small (it is used in the proof of Lemma EC.5).
--
--   **Formalization Note** The statement is deterministic in $\Sigma,\hat\Sigma$; the matrices are named `M0` and `Mh`. The printed hypothesis bound reads $\kappa/(32|S|)$; the constant of the hypothesis on $\Sigma$, $\kappa_0$, is used, as in Bühlmann and van de Geer's Corollary 6.8.
-- source:
--   Wang, Wei and Yao, Online Learning and Decision-Making under Generalized Linear Model with High-Dimensional Data, arXiv:1812.02962v1, p. ec12, Lemma EC.4 (from Bühlmann and van de Geer 2011, Statistics for High-Dimensional Data, Corollary 6.8)

import Mathlib
import Definitions.hex_51.hex_81.Def_GMCPBandit_Regret_Model

open MeasureTheory ProbabilityTheory

namespace GMCPBandit.Regret

/-- **Lemma EC.4** (p. ec12; Bühlmann–van de Geer, Corollary 6.8). If `‖u_S‖₁² ≤ (|S|/κ₀) uᵀΣu` for
every `u` in the cone `‖u_{Sᶜ}‖₁ ≤ 3‖u_S‖₁`, and `Σ̂` differs from `Σ` entrywise by at most
`κ₀/(32|S|)`, then `‖u_S‖₁² ≤ (|S|/(κ₀/2)) uᵀΣ̂u` on the same cone. (In the paper `Σ = 𝔼[z zᵀ]` and
`Σ̂ = (1/n)∑ⱼ zⱼzⱼᵀ`; the statement is deterministic in `Σ, Σ̂`.) -/
theorem lemma_EC_4 {d : ℕ} (S : Finset (Fin d)) (κ0 : ℝ) (hκ0 : 0 < κ0)
    (M0 Mh : Matrix (Fin d) (Fin d) ℝ)
    (hRE : ∀ u : Fin d → ℝ, l1 (restrictTo Sᶜ u) ≤ 3 * l1 (restrictTo S u) →
      l1 (restrictTo S u) ^ 2 ≤ (S.card : ℝ) / κ0 * (u ⬝ᵥ M0.mulVec u))
    (hdev : ∀ i j, |Mh i j - M0 i j| ≤ κ0 / (32 * S.card)) :
    ∀ u : Fin d → ℝ, l1 (restrictTo Sᶜ u) ≤ 3 * l1 (restrictTo S u) →
      l1 (restrictTo S u) ^ 2 ≤ (S.card : ℝ) / (κ0 / 2) * (u ⬝ᵥ Mh.mulVec u) := by sorry

end GMCPBandit.Regret
