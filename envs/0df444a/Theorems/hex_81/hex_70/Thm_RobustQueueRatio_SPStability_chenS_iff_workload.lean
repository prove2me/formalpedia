-- Prove2me | Theorems.hex_81.hex_70.Thm_RobustQueueRatio_SPStability_chenS_iff_workload
-- name    : RobustQueueRatio.SPStability.chenS_iff_workload
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T08:56:18.308868+00:00
-- url     : https://prove2.me/theorems/81703e17-b259-50ac-9627-0bbeb9b1dd69
-- title:
--   Chen-$\mathcal S$ in workload coordinates
-- statement:
--   Let $B$ be an invertible real $J\times J$ matrix, $p\in\mathbb R^J$, $R=B^{-1}$ and $\theta=Rp$. Then
--
--   $$
--   (R,\theta)\ \text{is Chen-}\mathcal S \iff R \text{ is completely-}\mathcal S\ \text{and there is } h>0 \text{ that is a Chen certificate for } (B,p) \text{ in workload coordinates}.
--   $$
--
--   Here Chen-$\mathcal S$ is Definition 5 of the source: $R$ is completely-$\mathcal S$ and some $h>0$ satisfies $h_a^{\top}[\theta_a+R_{ab}u]<0$ for every partition $(a,b)$ with $a\neq\emptyset$ and every $u\ge0$ with $\theta_b+R_{bb}u=0$. A Chen certificate in workload coordinates asks instead that $\sum_ih_iy_i<0$ for every $y$ vanishing off a nonempty $a$ with $(By)_a=p_a$ and $(By)_{a^{\mathrm c}}\ge p_{a^{\mathrm c}}$. The two conditions match under the change of variables $y=\theta+Ru$, $u=By-p$.
--
--   This lets one argue about Chen-$\mathcal S$ of $(R_\Delta,\theta_\Delta)$ through $B=R_\Delta^{-1}=CMQ\Delta$, which depends affinely on the ratio matrix $\Delta$, with $p=\rho-e$.
-- source:
--   Zhao, Gurvich & Hasenbein, A Hierarchical Approach to Robust Stability of Multiclass Queueing Networks, arXiv:2303.17746v3: Definition 5 (p. 10), Theorem 5(ii) (p. 13), Theorem 6 (p. 14), proof of Theorem 5 (pp. 27-29). Reformulation of Definition 5 (inequality (2.8)) under y = θ + R u.

import Mathlib
import Definitions.hex_ea.hex_61.Def_RobustQueueRatio_SPStability_ChenS
import Definitions.hex_e1.hex_9a.Def_RobustQueueRatio_SPStability_WorkloadChenCert
open Matrix

namespace RobustQueueRatio.SPStability

theorem chenS_iff_workload {J : ℕ} (B : Matrix (Fin J) (Fin J) ℝ) (p : Fin J → ℝ)
    (hB : IsUnit B.det) :
    IsChenS B⁻¹ (B⁻¹ *ᵥ p) ↔
      IsCompletelyS B⁻¹ ∧ ∃ h : Fin J → ℝ, (∀ j, 0 < h j) ∧ IsWorkloadChenCert B p h := by sorry

end RobustQueueRatio.SPStability
