-- Prove2me | Theorems.hex_9f.hex_56.Thm_DynPrincipalAgent_HJB_proposition_4_2_stop_upper_admissible_optional
-- name    : DynPrincipalAgent.HJB.proposition_4_2_stop_upper_admissible_optional
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T19:02:50.566307+00:00
-- url     : https://prove2.me/theorems/9f561f73-ba96-50c9-8ad7-04e49748be6e
-- title:
--   (4.15): stopping a contract at an optional upper-barrier time and paying $(C_0,0)$ keeps it admissible
-- statement:
--   Let Assumption 2.2 hold and $t<T$. Let $(\eta,Z)\in\mathcal A^\theta_{t,x}$ be an admissible contract, with $J$ a continuous version of $\int Z\,dB$ and continuation value $\mathcal X=\mathcal X^{\theta;t,x,\eta,Z}$ of (2.14). Let $\tau$ be an $\mathbb F^t$-optional time ($\{\tau<s\}\in\mathcal F^t_s$) with $t\le\tau\le T$ and $\mathcal X_\tau=\overline L^\theta_\tau$ almost surely. Then the contract
--   $$
--   (\eta'_s,Z'_s)=(\eta_s,Z_s)\,\mathbf 1_{\{s\le\tau\}}+(C_0,0)\,\mathbf 1_{\{s>\tau\}}
--   $$
--   is in $\mathcal A^\theta_{t,x}$. Its stochastic integral has the continuous version $J'_s=J_{\tau\wedge((s\vee t)\wedge T)}-J_t$.
--
--   This is the branch $\mathbf 1_{\{\tau=\overline\tau\}}(C_0,0)$ of the contract (4.15) in the proof of Proposition 4.2 (i). Here $\overline\tau$, the hitting time of the upper barrier, is only an optional time.
--
--   **Formalization Note.** The switch is at $\{s\le\tau\}$ instead of $[t,\tau)$, a single-time change that affects no integral.
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, Remark 3.5 (p. 14), Lemma 4.7 (4.13) and proof of Proposition 4.2 (i) (4.15), pp. 21; quitting times (3.9).

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
theorem proposition_4_2_stop_upper_admissible_optional {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ) {Ω : Type} [mΩ : MeasurableSpace Ω] (hM : M.A22) (S : Setting Ω) {t : ℝ≥0} (htT : t < M.T) {x : ℝ}
    {η Z J : ℝ≥0 → Ω → ℝ} (hA : M.InAWith S θ t x η Z J) {τ : Ω → ℝ≥0}
    (hτ : ∀ s, MeasurableSet[S.filt t s] {ω | τ ω < s}) (hτt : ∀ ω, t ≤ τ ω)
    (hτT : ∀ ω, τ ω ≤ M.T)
    (hhit : ∀ᵐ ω ∂S.P, M.fwd θ t x η Z J (τ ω) ω = M.Lbar θ (τ ω)) :
    ∃ J', M.InAWith S θ t x (fun s ω => if s ≤ τ ω then η s ω else M.C₀)
        (fun s ω => if s ≤ τ ω then Z s ω else 0) J' ∧
      ∀ᵐ ω ∂S.P, ∀ s, J' s ω = J (min (τ ω) (min (max s t) M.T)) ω - J t ω := by sorry
end DynPrincipalAgent.HJB
