-- Prove2me | Theorems.hex_6a.hex_db.Thm_DynPrincipalAgent_HJB_proposition_4_2_concat_hit
-- name    : DynPrincipalAgent.HJB.proposition_4_2_concat_hit
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T18:00:31.977103+00:00
-- url     : https://prove2.me/theorems/6adbf3ec-df93-5693-b325-9b7af737d197
-- title:
--   Prop 4.2 (ii) Step 1: equal quitting times for the concatenated contract
-- statement:
--   Let $u$ and $v$ be two real processes, $t\le t_1$, and fix $\omega$. Suppose $u_s(\omega)>0$ for $s\in[t,t_1)$, and $u_s(\omega)=v_s(\omega)$ for $s\in[t_1,T]$. Then the first hitting time of $(-\infty,0]$ by $u$ in $[t,T]$ equals that of $v$ in $[t_1,T]$, both capped at $T$:
--   $$
--   \inf\{s\in[t,T]:u_s\le0\}\wedge T=\inf\{s\in[t_1,T]:v_s\le0\}\wedge T .
--   $$
--
--   Applied to $u=X^{\theta;t,x,\eta^\delta,Z^\delta}-\underline L^\theta$ and $v=X^{\theta;t_1,x_1,\eta,Z}-\underline L^\theta$, this gives the equality of quitting times $\tau^{\theta;0,x,\eta^\delta,Z^\delta}=\tau^{\theta;\delta,x_\delta,\eta,Z}$ in Step 1 of the proof of Proposition 4.2 (ii). The deterministic prefix keeps $X$ strictly above $\underline L^\theta$ on $[0,\delta]$ (`proposition_4_2_step1_path`), and the two utilities agree after $\delta$ (`proposition_4_2_concat_fwd`).
--
--   **Formalization Note** Hitting times are Lean's `hittingBtwn` with target set $(-\infty,0]$, exactly as in the definition of the quitting time `Model.hitTime`.
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, proof of Proposition 4.2 (ii), Step 1, p. 23: "(ηδ_s, Zδ_s) := (η0_s, 0)1_{[0,δ)}(s) + (η_s, Z_s)1_{[δ,T)}(s). One can easily see that X^{θ;0,x,ηδ,Zδ}_s = X^{θ;δ,xδ,η,Z}_s for s ∈ [δ,T], and τ^{θ;0,x,ηδ,Zδ} = τ^{θ;δ,xδ,η,Z}".

import Mathlib
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace DynPrincipalAgent.HJB
theorem proposition_4_2_concat_hit {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) {Ω : Type} (t t₁ : ℝ≥0) (htt₁ : t ≤ t₁) (u v : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (hpre : ∀ s, t ≤ s → s < t₁ → 0 < u s ω)
    (huv : ∀ s, t₁ ≤ s → s ≤ M.T → u s ω = v s ω) :
    hittingBtwn u (Iic 0) t M.T ω = hittingBtwn v (Iic 0) t₁ M.T ω := by sorry
end DynPrincipalAgent.HJB
