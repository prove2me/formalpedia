-- Prove2me | Theorems.hex_87.hex_73.Thm_DynPrincipalAgent_HJB_two_barrier_gap_continuous
-- name    : DynPrincipalAgent.HJB.two_barrier_gap_continuous
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T20:16:38.34855+00:00
-- url     : https://prove2.me/theorems/87731339-8adf-5182-a407-aad522fa65c3
-- title:
--   Continuity of the two-sided barrier gap of the state process
-- statement:
--   Let Assumptions 2.2 and 3.1 hold. Fix a type $\theta$, a start $(t,x)$ with $t\le T$, and a pre-admissible contract $(\eta,Z)$ on $[t,T]$:
--
--   1. $\eta\in\mathcal A^P_t$ and $Z\in\mathcal A^A_t$;
--   2. $J$ is a continuous version of $\int_t^\cdot Z\,dB$;
--   3. the drift of (2.14) is almost surely integrable on $[t,T]$.
--
--   Let $\mathcal X$ be the forward process (2.14). Then, almost surely, the two-sided gap
--
--   $$
--   s\mapsto \min\big(\mathcal X_s-\underline L^\theta_s,\ \overline L^\theta_s-\mathcal X_s\big)
--   $$
--
--   is continuous on $[t,T]$. Here $\underline L^\theta=R^\theta-c^\theta$ is the lower barrier (3.1) and $\overline L^\theta_s=\int_s^Tf(\theta;r,C_0)\,dr$ is the upper barrier (2.17).
--
--   The first time this gap vanishes is the time at which the state process reaches one of the barriers $\underline L^\theta$ or $\overline L^\theta$. This continuity is what makes that time, which is the switching time $\tau^\delta$ of the contract (4.13) in the proof of Lemma 4.7, well behaved.
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, Remark 3.5 and the proof of Lemma 4.7 (contract (4.13), p. 42); forward process (2.14), barriers (2.17), (3.1).

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
theorem two_barrier_gap_continuous {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ) {Ω : Type} [mΩ : MeasurableSpace Ω] (hM : M.A22) (h31 : M.A31) (S : Setting Ω) {t : ℝ≥0} (htT : t ≤ M.T) {x : ℝ}
    {η Z J : ℝ≥0 → Ω → ℝ} (hA : M.IsAP S t η ∧ M.IsAA S t Z ∧ M.IsStochInt S t Z J ∧
      ∀ᵐ ω ∂S.P, IntegrableOn (M.drift θ η Z ω) (Icc (t : ℝ) M.T)) :
    ∀ᵐ ω ∂S.P, ContinuousOn (fun s => min (M.fwd θ t x η Z J s ω - M.Lund θ s)
      (M.Lbar θ s - M.fwd θ t x η Z J s ω)) (Icc t M.T) := by sorry
end DynPrincipalAgent.HJB
