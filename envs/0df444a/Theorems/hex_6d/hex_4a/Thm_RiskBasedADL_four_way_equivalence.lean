-- Prove2me | Theorems.hex_6d.hex_4a.Thm_RiskBasedADL_four_way_equivalence
-- name    : RiskBasedADL.four_way_equivalence
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:18:16.740375+00:00
-- url     : https://prove2.me/theorems/6d4a56f4-7bfa-59a2-91de-2af28076c37c
-- title:
--   Proposition A.8 — conditions (a)–(d) of Theorem 2.4 are equivalent
-- statement:
--   Under Assumptions 2.1–2.3, the following are equivalent for every $x\in X$:
--   - (a) $x$ minimizes the expected loss (6);
--   - (b) $x$ minimizes the maximal post-ADL leverage (7);
--   - (c) $x$ is a threshold rule on leverage;
--   - (d) $L(x,p)\le L(y,p)$ for all $y\in X$ and $p\in\mathbb R$.
--
--   Differences from the source:
--   - encoding: maxᵢ over the accounts → ⨆ over Fin n; reason: Assumption 2.1 with Q > 0 forces n ≥ 1, so ⨆ is the maximum
-- source:
--   Campbell, Hey, Moallemi, Nutz, Risk-Based Auto-Deleveraging, arXiv:2603.15963v2, Proposition A.8, p. 44

import Mathlib
import Definitions.hex_c0.hex_f7.Def_RiskBasedADL_SingleAsset
import Definitions.hex_f7.hex_56.Def_RiskBasedADL_PriceModel

open MeasureTheory

namespace RiskBasedADL

/-- **Proposition A.8** (Equivalence; arXiv:2603.15963v2, Proposition A.8, p. 44). Under Assumptions 2.1–2.3, for
any `x ∈ X`, conditions (a), (b), (c) and (d) of Theorem 2.4 are equivalent: (a) `x` solves (6);
(b) `x` solves (7); (c) `x` is a threshold rule on leverage; (d) `x` is a simultaneous pointwise
minimizer of realized loss. -/
theorem four_way_equivalence {n : ℕ} (M : SingleAssetModel n) (h21 : M.Assumption21) (h22 : M.Assumption22)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (pT : Ω → ℝ)
    (h23 : Assumption23 P M.pτ pT) :
    ∀ x ∈ M.feasible, List.TFAE [M.SolvesExpectedLoss P pT x, M.SolvesMinimax x,
      M.IsThresholdRule x, M.IsPointwiseMinimizer x] := by sorry

end RiskBasedADL
