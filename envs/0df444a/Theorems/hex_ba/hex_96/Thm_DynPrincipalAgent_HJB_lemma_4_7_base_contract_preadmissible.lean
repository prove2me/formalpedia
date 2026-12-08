-- Prove2me | Theorems.hex_ba.hex_96.Thm_DynPrincipalAgent_HJB_lemma_4_7_base_contract_preadmissible
-- name    : DynPrincipalAgent.HJB.lemma_4_7_base_contract_preadmissible
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T19:17:01.845184+00:00
-- url     : https://prove2.me/theorems/ba96b664-38ce-5f1f-ba18-26d4c177b44c
-- title:
--   The base contract $(C_0,1)$ of (4.13) is pre-admissible
-- statement:
--   Assume Assumption 2.2 and let $t\le T$. Consider the constant contract $(\eta,Z)\equiv(C_0,1)$ used before the stopping time in (4.13) of Lemma 4.7. Then:
--
--   1. $\eta\equiv C_0\in\mathcal A^P_t$: it is $\mathbb F^t$-progressively measurable and $-|C_0|\le\eta_s\le C_0$;
--   2. $Z\equiv1\in\mathcal A^A_t$: for every $s\in[t,T]$ and $A\in\mathcal F^t_s$,
--   $$
--   \mathbb E^{\mathbb P}\Big[\mathbf 1_A\int_s^T|Z_r|^2\,dr\Big]\le T\,\mathbb P(A);
--   $$
--   3. the shifted Brownian motion $B^t_s=B_{s\vee t}-B_t$ is a continuous version of the Itô integral $\int_0^s Z_r\mathbf 1_{[t,T]}(r)\,dB_r$ in the filtration $\mathbb F^t$;
--   4. almost surely, the drift $r\mapsto f(\theta;r,C_0)+H(\theta;r,1)$ of (2.14) is integrable on $[t,T]$.
--
--   The contract $(C_0,1)$ lacks only the terminal condition $\mathcal X_T=0$ of $\mathcal A^\theta_{t,x}$. In Lemma 4.7 it is used only up to a stopping time, after which the deterministic contract (3.6) supplies the terminal condition.
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, Lemma 4.7, (4.13) (the contract (C_0,1) before tau^delta); Definition 2.1 and (2.15).

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
theorem lemma_4_7_base_contract_preadmissible {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ) {Ω : Type} [mΩ : MeasurableSpace Ω] (hM : M.A22) (S : Setting Ω) {t : ℝ≥0} (htT : t ≤ M.T) :
    M.IsAP S t (fun _ _ => M.C₀) ∧ M.IsAA S t (fun _ _ => (1 : ℝ)) ∧
      M.IsStochInt S t (fun _ _ => (1 : ℝ)) (S.shiftB t) ∧
      ∀ᵐ ω ∂S.P, IntegrableOn (M.drift θ (fun _ _ => M.C₀) (fun _ _ => (1 : ℝ)) ω)
        (Icc (t : ℝ) M.T) := by sorry
end DynPrincipalAgent.HJB
