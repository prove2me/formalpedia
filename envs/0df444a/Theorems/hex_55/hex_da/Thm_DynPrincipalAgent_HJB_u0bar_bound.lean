-- Prove2me | Theorems.hex_55.hex_da.Thm_DynPrincipalAgent_HJB_u0bar_bound
-- name    : DynPrincipalAgent.HJB.u0bar_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T07:44:38.31716+00:00
-- url     : https://prove2.me/theorems/55da680c-ea0e-5a37-8302-cf18e4a86f1e
-- title:
--   Lemma 3.6: $|u_0(t)+c^P_t|\le C\sqrt{T-t}$
-- statement:
--   Let Assumptions 2.2 and 2.7 hold, and recall the value of a new hire (3.7),
--   $$u_0(t)=\sup_{\tilde\theta\in\Theta}V^P_0(\tilde\theta;t)-c^P_t .$$
--   There is a constant $C>0$, depending only on $T$, $C_0$ and $\Lambda_0$, such that for every $t\in[0,T)$
--   $$\big|u_0(t)+c^P_t\big|=\Big|\sup_{\tilde\theta\in\Theta}V^P_0(\tilde\theta;t)\Big|\le C\sqrt{T-t}.$$
--
--   This is the conclusion drawn at the start of the proof of Lemma 3.6: $u_0$ is bounded (as $c^P$ is bounded), and $u_0(t)+c^P_t\to0$ as $t\uparrow T$, uniformly in the model data. It is the boundary behaviour of $u_0$ at the terminal time used throughout Sections 3–6.
--
--   **Formalization Note** The supremum over types is `iSup`, with the convention that an empty or unbounded supremum is $0$. The bound is proved uniformly in $\tilde\theta$, so it holds for the supremum in every case.
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, Appendix, proof of Lemma 3.6, p. 42 ("Then |V^P_0(θ;t)| ≤ C√(T−t)[L̄^θ_t − R^θ_t + T − t − R^θ_t]^{1/2}. This implies u0 is bounded"); u0 from (3.7), p. 15.

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls
import Definitions.hex_d9.hex_7a.Def_DynPrincipalAgent_HJB_SelfEnforcing

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
theorem u0bar_bound (T : ℝ≥0) (C₀ Λ₀ : ℝ) : ∃ C : ℝ, 0 < C ∧
    ∀ {Θ : Type} [MeasurableSpace Θ] (M : Model Θ), M.T = T → M.C₀ = C₀ → M.Λ₀ = Λ₀ → M.A22 →
    M.A27 → ∀ {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω) (t : ℝ), 0 ≤ t → t < M.T →
      |M.u0bar S t + M.cP t| ≤ C * Real.sqrt ((M.T : ℝ) - t) := by sorry
end DynPrincipalAgent.HJB
