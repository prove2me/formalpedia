-- Prove2me | Theorems.hex_6e.hex_38.Thm_CalibMechDesign_prefixTypeOccupation
-- name    : CalibMechDesign.prefixTypeOccupation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T23:06:24.732837+00:00
-- url     : https://prove2.me/theorems/6e385f9a-8e47-5336-b24e-56a67fa514ce
-- title:
--   Type frequencies conditional on a finite public prefix
-- statement:
--   Let $h$ be a truthful public history and $m_h$ its probability. The cumulative occupation of each type $t$, restricted to this event, satisfies
--   $$\sum_{s,a}X_h^T(s,t,a)\longrightarrow m_h f(t).$$
--   This also covers zero-probability histories and types.
-- source:
--   Doval and Smolin, Calibrated Mechanism Design, https://arxiv.org/pdf/2512.17858v2, Appendix C.2.1, type independence in the conditional occupation decomposition, pp. 49–52, (C.25)–(C.27).

import Theorems.hex_6f.hex_7c.Thm_CalibMechDesign_truthfulPrefixMass
import Theorems.hex_1a.hex_b2.Thm_CalibMechDesign_prefixContinuationTest
open CalibMechDesign CalibMechDesign.PrefixOccupation Finset Classical Filter Topology
open CalibMechDesign.PlayTable

theorem CalibMechDesign.prefixTypeOccupation {Ω Θ A : Type*} [Fintype Ω] [Fintype Θ] [Fintype A]
    (p : Belief Ω) (f : Θ → ℝ) (hf : f ∈ stdSimplex ℝ Θ)
    (Q : Chance Ω Θ A) (hQ : ∀ n s m a j, Q n s m a j ∈ stdSimplex ℝ A) :
    let P := mass p.val f Q
    ∀ k (h : Word Θ A k) (t : Θ), Tendsto (fun T => ∑ s, ∑ a, marked P h T s t a) atTop
      (𝓝 ((∑ s, P k s h)*f t)) := by sorry
