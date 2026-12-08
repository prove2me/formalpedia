-- Prove2me | Theorems.hex_b9.hex_b7.Thm_DynPrincipalAgent_HJB_preadmissible_stopped_state_progressive
-- name    : DynPrincipalAgent.HJB.preadmissible_stopped_state_progressive
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T20:16:38.065994+00:00
-- url     : https://prove2.me/theorems/b9b78e65-a943-5336-a292-cb7dcf803393
-- title:
--   Progressive version of the stopped state of a pre-admissible contract
-- statement:
--   Let Assumption 2.2 hold and fix a type $\theta$ and a start $(t,x)$. Let $(\eta,Z)$ be a pre-admissible contract on $[t,T]$:
--
--   1. $\eta\in\mathcal A^P_t$ and $Z\in\mathcal A^A_t$;
--   2. $J$ is a continuous version of $\int_t^\cdot Z_r\,dB_r$;
--   3. the drift $r\mapsto f(\theta;r,\eta_r)+H(\theta;r,Z_r)$ of (2.14) is almost surely integrable on $[t,T]$.
--
--   No terminal condition $\mathcal X_T=0$ is required. Let
--
--   $$
--   \mathcal X_s=x-\int_t^s\big[f(\theta;r,\eta_r)+H(\theta;r,Z_r)\big]dr+J_s-J_t
--   $$
--
--   be the forward process (2.14). Let $\tau\in[t,T]$ be an $\mathbb F^t$-optional time, that is, $\{\tau<s\}\in\mathcal F^t_s$ for all $s$.
--
--   Then there is a random variable $\xi$ with $\xi=\mathcal X_\tau$ almost surely such that the process $(s,\omega)\mapsto \xi(\omega)\mathbf 1_{\{\tau(\omega)<s\}}$ is $\mathbb F^t$-progressively measurable. In particular, $\xi$ is $\mathcal F^t_{\tau+}$-measurable.
--
--   This is the measurability needed to restart a contract at the random time and state $(\tau,\mathcal X_\tau)$, as in Remark 3.5 and the concatenation (4.13) of Lemma 4.7. The filtration is not completed, so $\mathcal X_\tau$ itself need not be adapted; $\xi$ is a version of it that is.
--
--   **Formalization Note.** Progressive measurability is stated as strong measurability on $[0,i]\times\Omega$ with respect to $\mathcal B([0,i])\otimes\mathcal F^t_i$, for every $i$.
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, Remark 3.5 and the proof of Lemma 4.7 (contract (4.13), p. 42); forward process (2.14), barriers (2.17), (3.1).

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
theorem preadmissible_stopped_state_progressive {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ) {Ω : Type} [mΩ : MeasurableSpace Ω] (hM : M.A22) (S : Setting Ω) {t : ℝ≥0} {x : ℝ}
    {η Z J : ℝ≥0 → Ω → ℝ} (hA : M.IsAP S t η ∧ M.IsAA S t Z ∧ M.IsStochInt S t Z J ∧
      ∀ᵐ ω ∂S.P, IntegrableOn (M.drift θ η Z ω) (Icc (t : ℝ) M.T)) {τ : Ω → ℝ≥0}
    (hτ : ∀ s, MeasurableSet[S.filt t s] {ω | τ ω < s}) (hτt : ∀ ω, t ≤ τ ω)
    (hτT : ∀ ω, τ ω ≤ M.T) :
    ∃ ξ : Ω → ℝ,
      (∀ i, StronglyMeasurable[Subtype.instMeasurableSpace.prod (S.filt t i)]
        (fun q : Iic i × Ω => if τ q.2 < (q.1 : ℝ≥0) then ξ q.2 else 0)) ∧
      ∀ᵐ ω ∂S.P, ξ ω = M.fwd θ t x η Z J (τ ω) ω := by sorry
end DynPrincipalAgent.HJB
