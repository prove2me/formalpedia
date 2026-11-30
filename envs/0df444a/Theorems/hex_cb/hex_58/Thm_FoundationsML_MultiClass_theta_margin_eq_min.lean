-- Prove2me | Theorems.hex_cb.hex_58.Thm_FoundationsML_MultiClass_theta_margin_eq_min
-- name    : FoundationsML.MultiClass.theta_margin_eq_min
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T23:58:00.832274+00:00
-- url     : https://prove2.me/theorems/cb58099e-d480-5c81-bfb7-77ae9310242d
-- title:
--   $\rho_{\theta,h}=\min\{\theta,\rho_h\}$
-- statement:
--   The $\theta$-margin used in the proof of the multi-class margin bound (Theorem 9.2) is the ordinary margin truncated at $\theta$.
--
--   Let $\mathcal Y$ be a finite label set with at least two elements, $h:\mathcal X\times\mathcal Y\to\mathbb R$ a scoring function and $\theta\in\mathbb R$. The $\theta$-margin is
--   $$
--   \rho_{\theta,h}(x,y)=\min_{y'\in\mathcal Y}\bigl(h(x,y)-h(x,y')+\theta\,1_{y'=y}\bigr),
--   $$
--   and the margin is $\rho_h(x,y)=h(x,y)-\max_{y'\neq y}h(x,y')$. Then for every $(x,y)$:
--
--   1. $$\rho_{\theta,h}(x,y)=\min\{\theta,\ \rho_h(x,y)\};$$
--   2. if $\theta>0$, then $\rho_{\theta,h}(x,y)\le0$ if and only if $\rho_h(x,y)\le0$.
--
--   Part 1 explains both observations in the book's proof: $\rho_{\theta,h}\le\rho_h$, and $\Phi_\rho(\rho_{2\rho,h})=\Phi_\rho(\rho_h)$. Part 2 shows that the book's inequality $\mathbb E[1_{\rho_h(x,y)\le0}]\le\mathbb E[1_{\rho_{\theta,h}(x,y)\le0}]$ is in fact an equality for every $\theta>0$.
--
--   **Formalization Note.** The minimum over the finite type $\mathcal Y$ is written as an infimum `⨅ y'`, and $\rho_h$ is the platform's `MarginFunction`.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, p. 217 (PDF p. 234), proof of Theorem 9.2: definition of rho_{theta,h}, the chain showing rho_{theta,h}(x,y) <= rho_h(x,y), and 'E[1_{rho_h(x,y)<=0}] <= E[1_{rho_{theta,h}(x,y)<=0}]'.

import Definitions.hex_5b.hex_e5.Def_FoundationsML_MultiClass_MarginFunction_v2

namespace FoundationsML.MultiClass
theorem theta_margin_eq_min {X Y : Type*} [Fintype Y] [DecidableEq Y] [Nontrivial Y]
    (h : X × Y → ℝ) (θ : ℝ) (x : X) (y : Y) :
    (⨅ y' : Y, (h (x, y) - h (x, y') + θ * (if y' = y then 1 else 0)))
        = min θ (MarginFunction h x y) ∧
    (0 < θ → ((⨅ y' : Y, (h (x, y) - h (x, y') + θ * (if y' = y then 1 else 0))) ≤ 0 ↔
      MarginFunction h x y ≤ 0)) := by sorry

end FoundationsML.MultiClass
