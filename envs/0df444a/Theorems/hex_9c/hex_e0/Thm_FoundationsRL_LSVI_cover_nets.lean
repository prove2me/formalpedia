-- Prove2me | Theorems.hex_9c.hex_e0.Thm_FoundationsRL_LSVI_cover_nets
-- name    : FoundationsRL.LSVI.cover_nets
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T04:38:24.758059+00:00
-- url     : https://prove2.me/theorems/9ce0b51f-3067-577d-a2f3-badf46d839af
-- title:
--   Covering numbers of the linear class and of the class (7.10)
-- statement:
--   Finite nets for the parameter sets of the regression analysis.
--
--   There is an absolute constant $K_0>0$ such that for every feature map $\phi$ with $\|\phi(x,b)\|\le1$, every $d,T\ge1$ and $R_c\ge0$ there are finite sets $N_\Delta\subset\mathbb R^d$ and $N_V\subset\mathbb R^d\times\mathbb R^{d\times d}$ with:
--
--   1. every $\Delta'\in N_\Delta$ has $\|\Delta'\|\le4\sqrt d+1$, and every $\Delta$ with $\|\Delta\|\le4\sqrt d$ is within $1/T$ of some $\Delta'\in N_\Delta$;
--   2. for every $\theta$ with $\|\theta\|\le2\sqrt d$ and every $\Lambda$ with $|\Lambda_{ij}|\le R_c$ there is $(\theta',\Lambda')\in N_V$ with $\sup_x|V_{\theta,\Lambda}(x)-V_{\theta',\Lambda'}(x)|\le 1/(8\sqrt d\,T)$;
--   3. $$\log|N_\Delta|+\log|N_V|\le K_0\,d^2\big(\log(1+R_c)+\log(2+dT)\big).$$
--
--   This is the covering-number estimate for the classes $\mathcal F$ and (7.10) invoked in the proof sketch of Lemma 27 (p. 136).
-- source:
--   Foster & Rakhlin, Foundations of Reinforcement Learning and Interactive Decision Making, arXiv:2312.16730v1, §7.2.2, pp. 134–137

import Mathlib
import Definitions.hex_a8.hex_48.Def_FoundationsRL_LSVI_EpisodicMDP
import Definitions.hex_dd.hex_0b.Def_FoundationsRL_LSVI_IsLowRank
import Definitions.hex_1e.hex_f7.Def_FoundationsRL_LSVI_IsLSVITrace
import Definitions.hex_d4.hex_b5.Def_FoundationsRL_LSVI_IsLSVIUCBRun
import Definitions.hex_18.hex_a4.Def_FoundationsRL_LSVI_Aux

open MeasureTheory ProbabilityTheory

namespace FoundationsRL.LSVI

universe u v w

theorem cover_nets : ∃ K₀ : ℝ, 0 < K₀ ∧
    ∀ {S : Type u} {A : Type v} {d : ℕ} (ϕ : S → A → EuclideanSpace ℝ (Fin d)), (∀ x b, ‖ϕ x b‖ ≤ 1) →
    ∀ (T : ℕ), 1 ≤ d → 1 ≤ T → ∀ Rc : ℝ, 0 ≤ Rc →
    ∃ (NΔ : Finset (EuclideanSpace ℝ (Fin d)))
      (NV : Finset (EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ)),
      (∀ Δ' ∈ NΔ, ‖Δ'‖ ≤ 4 * Real.sqrt d + 1) ∧
      (∀ Δ : EuclideanSpace ℝ (Fin d), ‖Δ‖ ≤ 4 * Real.sqrt d → ∃ Δ' ∈ NΔ, ‖Δ - Δ'‖ ≤ 1 / T) ∧
      (∀ θ : EuclideanSpace ℝ (Fin d), ‖θ‖ ≤ 2 * Real.sqrt d →
        ∀ Λ : Matrix (Fin d) (Fin d) ℝ, (∀ i j, |Λ i j| ≤ Rc) →
        ∃ p ∈ NV, ∀ x, |vfun ϕ θ Λ x - vfun ϕ p.1 p.2 x| ≤ 1 / (8 * Real.sqrt d * T)) ∧
      Real.log NΔ.card + Real.log NV.card ≤
        K₀ * (d : ℝ) ^ 2 * (Real.log (1 + Rc) + Real.log (2 + (d : ℝ) * T)) := by
  sorry

end FoundationsRL.LSVI
