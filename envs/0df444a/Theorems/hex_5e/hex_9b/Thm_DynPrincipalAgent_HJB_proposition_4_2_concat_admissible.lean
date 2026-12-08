-- Prove2me | Theorems.hex_5e.hex_9b.Thm_DynPrincipalAgent_HJB_proposition_4_2_concat_admissible
-- name    : DynPrincipalAgent.HJB.proposition_4_2_concat_admissible
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T18:06:21.968971+00:00
-- url     : https://prove2.me/theorems/5e9b000a-3be9-54fa-8485-9b75f77114af
-- title:
--   Concatenated contract $(\eta^\delta,Z^\delta)\in\mathcal A^\theta_{t,x}$
-- statement:
--   Let $0\le t\le t_1\le T$ and $x\in\mathbb R$. Let $\eta^0:[t,t_1)\to\mathbb R$ be a deterministic measurable payment with $-K_0\le\eta^0\le C_0$, such that $r\mapsto f(\theta;r,\eta^0_r)$ is integrable on $[t,t_1]$. Put
--   $$
--   x_1=x-\int_t^{t_1}f(\theta;r,\eta^0_r)\,dr ,
--   $$
--   and let $(\eta,Z)\in\mathcal A^\theta_{t_1,x_1}$, with continuous version $J^1$ of $\int Z\,dB$ on $[t_1,T]$. Then the concatenated contract
--   $$
--   (\eta^\delta_r,Z^\delta_r)=\begin{cases}(\eta^0_r,0),& r<t_1,\\ (\eta_r,Z_r),& r\ge t_1,\end{cases}
--   $$
--   belongs to $\mathcal A^\theta_{t,x}$, with continuous version $J_s=J^1_{s\vee t_1}-J^1_{t_1}$ of $\int Z^\delta dB$ on $[t,T]$. Here $\mathcal A^\theta_{t,x}$ is (2.15): $\eta^\delta\in\mathcal A^P_t$, $Z^\delta\in\mathcal A^A_t$, the drift of (2.14) is a.s. integrable, and $\mathcal X^{\theta;t,x,\eta^\delta,Z^\delta}_T=0$.
--
--   This is the admissibility claim "$(\eta^\delta,Z^\delta)\in\mathcal A^\theta_{t,x}$" in Step 1 of the proof of Proposition 4.2 (ii) (p. 23), where $\eta^0$ is the deterministic contract (4.19) and $t_1=t+\delta$. The same concatenation is used for (4.11), (4.13) and (4.15).
--
--   **Formalization Note.** $\mathcal A^P_t$, $\mathcal A^A_t$ and $\mathcal A^\theta_{t,x}$ are `Model.IsAP`, `Model.IsAA` and `Model.InAWith` of `Def_DynPrincipalAgent_HJB_Controls`. The assumption `A22` (Assumption 2.2) is used only for $H(\theta;r,0)=0$.
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, proof of Proposition 4.2 (ii), Step 1, p. 23 (the concatenated contract (η^δ, Z^δ) with η^0 from (4.19) is in A^θ_{t,x}, (2.15)).

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
theorem proposition_4_2_concat_admissible {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ) {Ω : Type} [mΩ : MeasurableSpace Ω] (hM : M.A22) (S : Setting Ω) {t t₁ : ℝ≥0} (htt₁ : t ≤ t₁) (ht₁T : t₁ ≤ M.T)
    (x : ℝ) (η₀ : ℝ≥0 → ℝ) (hη₀m : Measurable η₀)
    (hη₀b : ∃ K₀ : ℝ, ∀ r : ℝ≥0, t ≤ r → r < t₁ → -K₀ ≤ η₀ r ∧ η₀ r ≤ M.C₀)
    (h₀ : IntegrableOn (fun r : ℝ => M.f θ r (η₀ r.toNNReal)) (Icc (t : ℝ) t₁))
    {η Z J₁ : ℝ≥0 → Ω → ℝ}
    (hA : M.InAWith S θ t₁ (x - ∫ r in Icc (t : ℝ) t₁, M.f θ r (η₀ r.toNNReal)) η Z J₁) :
    M.InAWith S θ t x (fun r ω => if r < t₁ then η₀ r else η r ω)
      (fun r ω => if r < t₁ then 0 else Z r ω) (fun s ω => J₁ (max s t₁) ω - J₁ t₁ ω) := by sorry
end DynPrincipalAgent.HJB
