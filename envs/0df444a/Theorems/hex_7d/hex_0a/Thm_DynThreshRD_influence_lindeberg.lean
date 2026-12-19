-- Prove2me | Theorems.hex_7d.hex_0a.Thm_DynThreshRD_influence_lindeberg
-- name    : DynThreshRD.influence_lindeberg
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:42:48.62031+00:00
-- url     : https://prove2.me/theorems/7d0aaa7c-8d7d-5863-9f37-bdde288108c7
-- title:
--   Lindeberg tail condition for the unit influence vector
-- statement:
--   Let $W_n=(\psi^Y_n,\psi^A_n)$ be the influence vector for one trajectory under the corrected assumptions of Theorem 5. For every fixed $\epsilon>0$,
--   $$E[\|W_n\|^2\mathbf1_{\{\|W_n\|\ge\epsilon\sqrt n\}}]\longrightarrow0.$$
--   This is the Lindeberg condition for the normalized independent trajectory contributions in Lemma C.7.
-- source:
--   Ghosh and Wager, https://arxiv.org/pdf/2512.15244v2, proof of Lemma C.7, pp. 56 and 60–61 (vector form of the Lindeberg condition).

import Definitions.hex_04.hex_0a.Def_DynThreshRD_Conditions_v2
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter

open scoped Topology

namespace DynThreshRD
theorem influence_lindeberg (M : Model) (T : ℕ∞) (γ c : ℝ)
    (f : (t : ℕ) → PHist t → ℝ → ℝ) (K : ℝ → ℝ) (h : ℕ → ℝ) (Tn : ℕ → ℕ)
    (hcond : Thm5Conditions_v2 M T γ c f K h Tn) :
    ∀ ε : ℝ, 0 < ε →
      let W := fun n ω => pair (psiN M γ c K (h n) (Tn n) .Y ω) (psiN M γ c K (h n) (Tn n) .A ω)
      Tendsto (fun n : ℕ => ∫ ω, {ω' | ε * Real.sqrt (n : ℝ) ≤ ‖W n ω'‖}.indicator
        (fun ω' => ‖W n ω'‖^2) ω ∂(law M c)) atTop (𝓝 0) := by sorry
end DynThreshRD
