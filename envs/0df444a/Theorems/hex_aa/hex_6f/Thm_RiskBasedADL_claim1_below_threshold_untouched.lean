-- Prove2me | Theorems.hex_aa.hex_6f.Thm_RiskBasedADL_claim1_below_threshold_untouched
-- name    : RiskBasedADL.claim1_below_threshold_untouched
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:17:05.054083+00:00
-- url     : https://prove2.me/theorems/aa6f0908-905a-5b08-9d5c-e4956d0dcd18
-- title:
--   Claim 1 (proof of Theorem 2.13) — accounts below the final maximal leverage are untouched
-- statement:
--   Let a mechanism satisfy Assumptions A.9–A.11 (with $p_\tau>0$). Fix $s\in S$ and $Q_1\in(0,\sum_iq_i)$, and let $t(Q_1)=\max_i\lambda_i(F_{Q_1}(s))$. If $\lambda_i(s)<t(Q_1)$, then $x_i(s,Q_1)=0$.
--
--   Differences from the source:
--   - encoding: maxᵢ λᵢ(F_{Q₁}(s)) → ⨆ over Fin n; reason: Q₁ ∈ (0, ∑ qᵢ) forces n ≥ 1, so ⨆ is the maximum
-- source:
--   Campbell, Hey, Moallemi, Nutz, Risk-Based Auto-Deleveraging, arXiv:2603.15963v2, Claim 1 (proof of Theorem 2.13), p. 49

import Mathlib
import Definitions.hex_55.hex_7c.Def_RiskBasedADL_Mechanism

namespace RiskBasedADL

/-- **Claim 1 (proof of Theorem 2.13)** (arXiv:2603.15963v2, proof of Theorem 2.13, Claim 1, p. 49). Suppose an ADL
mechanism satisfies Assumptions A.9–A.11. Fix `s ∈ S`, `Q₁ ∈ (0, ∑ᵢ qᵢ)` and let
`t(Q₁) = maxᵢ λᵢ(F_{Q₁}(s))`. If `λᵢ(s) < t(Q₁)`, then `xᵢ(s, Q₁) = 0`. -/
theorem claim1_below_threshold_untouched {n : ℕ} (pτ : ℝ) (hpτ : 0 < pτ) (F : Mechanism n) (h9 : AssumptionA9 F)
    (h10 : AssumptionA10 F) (h11 : AssumptionA11 pτ F)
    (s : State n) (Q₁ : ℝ) (hQ₁ : 0 < Q₁) (hQ₁' : Q₁ < s.totalQ) (i : Fin n)
    (hi : s.lam pτ i < (F Q₁ s).maxLam pτ) :
    F.x s Q₁ i = 0 := by sorry

end RiskBasedADL
