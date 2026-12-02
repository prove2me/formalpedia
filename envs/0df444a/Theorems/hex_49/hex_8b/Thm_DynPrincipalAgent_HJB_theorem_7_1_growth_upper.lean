-- Prove2me | Theorems.hex_49.hex_8b.Thm_DynPrincipalAgent_HJB_theorem_7_1_growth_upper
-- name    : DynPrincipalAgent.HJB.theorem_7_1_growth_upper
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T15:13:31.744275+00:00
-- url     : https://prove2.me/theorems/498b7688-32b5-5e10-84e5-f5d130090ed7
-- title:
--   Theorem 7.1 (7.5): committed-contract reward $\le C\sqrt{(T-t)(\overline L^\theta_t-x+T-t-x)}$
-- statement:
--   Fix $T>0$, $C_0$ and $\Lambda_0$. There is a constant $C>0$, depending only on $T,C_0,\Lambda_0$, with the following property. For every model satisfying Assumption 2.2 with these constants, every type $\theta$, $0\le t<T$, $x\le\overline L^\theta_t$, every committed contract $(\eta,Z)\in\mathcal A^\theta_{t,x}$, and every version $I$ of the Itô integral defining $\mathbb P^{\theta,Z}$,
--   $$
--   \mathbb E^{\mathbb P^{\theta,Z}}\Big[\int_t^T\big(I^h(\theta;s,Z_s)-\eta_s\big)\,ds\Big]\ \le\ C\sqrt{(T-t)\big(\overline L^\theta_t-x+T-t-x\big)} .
--   $$
--   Hence the principal's value for committed contracts (7.1) satisfies the upper growth bound of (7.5):
--   $$u^S_0(\theta;t,x)\le C\sqrt{(T-t)\big(\overline L^\theta_t-x+T-t-x\big)}\le C'\sqrt{(T-t)(1-x)} .$$
--   The second form uses $\overline L^\theta_t\le0$; the bound grows like $\sqrt{-x(T-t)}$ as $x\to-\infty$, as in (7.5).
--
--   This is the growth estimate (7.5) of Theorem 7.1 (iii). It follows from the Cauchy–Schwarz/AM–GM estimate of the principal's reward (as in (2.20)), which controls $\mathbb E\int_t^T|Z_s|^2ds$ by the promised utility gap $\overline L^\theta_t-x$.
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, Theorem 7.1 (iii), growth condition (7.5), p. 35: "for ∀t < T, x ≤ L̄^θ_t, −C0(T − t) ≤ u^S_0(θ; t, x) ≤ C√(ρ(T − t) − x(T − t))", with u^S_0 from (7.1), p. 34 (sup over A^θ_{t,x} of J_P(θ;t,η) from (2.22)). The proofs are omitted in the paper ("similar, actually easier than those in Sections 3 and 4"); they follow Proposition 4.4 (lower bound via the contract of Lemma 3.4) and the estimate (2.20).

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
theorem theorem_7_1_growth_upper (T : ℝ≥0) (C₀ Λ₀ : ℝ) : ∃ C : ℝ, 0 < C ∧
    ∀ {Θ : Type} [MeasurableSpace Θ] (M : Model Θ), M.T = T → M.C₀ = C₀ → M.Λ₀ = Λ₀ → M.A22 →
    ∀ {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω) (θ : Θ) (t : ℝ≥0) (x : ℝ),
      t < M.T → x ≤ M.Lbar θ t →
      ∀ η Z : ℝ≥0 → Ω → ℝ, M.InA S θ t x η Z →
      ∀ I : ℝ≥0 → Ω → ℝ,
        IsItoIntegral (S.filt t) S.P M.T S.B (startAt t (M.alpha (fun _ _ => θ) Z)) I →
        ∫ ω, (∫ r in Icc (t : ℝ) M.T, (M.Ih θ r (Z r.toNNReal ω) - η r.toNNReal ω))
            ∂(M.girsanov S t (M.alpha (fun _ _ => θ) Z) I)
          ≤ C * Real.sqrt (((M.T : ℝ) - t) * (M.Lbar θ t - x + ((M.T : ℝ) - t - x))) := by sorry
end DynPrincipalAgent.HJB
