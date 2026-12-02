-- Prove2me | Theorems.hex_99.hex_26.Thm_DynPrincipalAgent_HJB_V0P_bound
-- name    : DynPrincipalAgent.HJB.V0P_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T07:40:11.102472+00:00
-- url     : https://prove2.me/theorems/99262297-b951-5ef2-bfe9-50412dc2bf0f
-- title:
--   Lemma 3.6: $|V^P_0(\theta;t)|\le C\sqrt{T-t}\,(\overline L^\theta_t-R^\theta_t+T-t-R^\theta_t)^{1/2}$
-- statement:
--   Let Assumption 2.2 hold. There is a constant $C>0$, depending only on $T$, $C_0$ and $\Lambda_0$, such that for every type $\theta$ and every $t\in[0,T)$ the principal's value over self-enforcing contracts (2.25),
--   $$V^P_0(\theta;t)=\sup\Big\{J_P(\theta;t,\eta):\ \eta\in\mathcal A^P_t,\ Y^{\theta,\eta}_s\ge R^\theta_s\ \text{for } s\in[t,T]\Big\},$$
--   satisfies
--   $$|V^P_0(\theta;t)|\le C\sqrt{T-t}\,\Big(\overline L^\theta_t-R^\theta_t+T-t-R^\theta_t\Big)^{1/2}.$$
--
--   This is the display in the proof of Lemma 3.6. Under Assumption 2.7, $\overline L^\theta_t\le0$ and $R^\theta_t\ge-\Lambda_0$, so the right side is at most $C\sqrt{(T-t)(T+2\Lambda_0)}$ uniformly in $\theta$. Hence $u_0(t)=\sup_\theta V^P_0(\theta;t)-c^P_t$ is bounded, and $V^P_0(\theta;t)\to0$ uniformly in $\theta$ as $t\uparrow T$.
--
--   **Formalization Note** $V^P_0$ is `V0P`, the supremum of the recorded values `valSet0` of $J_P$ in forward form (Remark 7.3), with the convention $\sup\emptyset=0$. The bound is proved for every recorded value and hence holds for the supremum, including when the value set is empty.
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, Appendix, proof of Lemma 3.6, p. 42 ("Then |V^P_0(θ;t)| ≤ C√(T−t) [L̄^θ_t − R^θ_t + T − t − R^θ_t]^{1/2}. This implies u0 is bounded"); V^P_0 from (2.25), p. 12.

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls
import Definitions.hex_d9.hex_7a.Def_DynPrincipalAgent_HJB_SelfEnforcing

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
theorem V0P_bound (T : ℝ≥0) (C₀ Λ₀ : ℝ) : ∃ C : ℝ, 0 < C ∧
    ∀ {Θ : Type} [MeasurableSpace Θ] (M : Model Θ), M.T = T → M.C₀ = C₀ → M.Λ₀ = Λ₀ → M.A22 →
    ∀ {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω) (θ : Θ) (t : ℝ), 0 ≤ t → t < M.T →
      |M.V0P S θ t| ≤ C * Real.sqrt (((M.T : ℝ) - t) *
        (M.Lbar θ t - M.R θ t + ((M.T : ℝ) - t - M.R θ t))) := by sorry
end DynPrincipalAgent.HJB
