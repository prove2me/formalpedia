-- Prove2me | Theorems.hex_7d.hex_d9.Thm_RiskBasedADL_minimax_leverage_policy
-- name    : RiskBasedADL.minimax_leverage_policy
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:18:48.445463+00:00
-- url     : https://prove2.me/theorems/7dd98263-e6ce-5fe1-bda4-b37f26aaa247
-- title:
--   Theorem 2.4 — minimax leverage policy: (a)–(d) equivalent; unique water-filling optimum
-- statement:
--   Let Assumptions 2.1–2.3 hold. For every feasible $x\in X$, the following are equivalent:
--   - (a) $x$ minimizes the expected loss $\mathbb E[L(x,p_T)]$ (6);
--   - (b) $x$ minimizes $\max_i\ell_i(x_i)$ over $X$ (7);
--   - (c) for some $t\in[0,\max_i\ell_i(0)]$, $x_i>0\Rightarrow\ell_i(x_i)=t$ and $x_i=0\Rightarrow\ell_i(0)\le t$;
--   - (d) $L(x,p)\le L(y,p)$ for every $y\in X$ and $p\in\mathbb R$.
--
--   The equation $\sum_i(q_i-(E_i/p_\tau)t)_+=Q$ (8) has exactly one real root $t^\star$, and $t^\star>0$. The water-filling rule $x^\star_i=(q_i-(E_i/p_\tau)t^\star)_+$ lies in $X$ and is the unique optimal allocation: a feasible $x$ satisfies (a) (equivalently (b), (c) or (d)) iff $x=x^\star$.
--
--   Differences from the source:
--   - encoding: maxᵢ over the accounts → ⨆ over Fin n; reason: Assumption 2.1 with Q > 0 forces n ≥ 1, so ⨆ is the maximum
--   - encoding: "the unique optimal allocation for (a)–(d) is the water-filling rule" → x⋆ ∈ X and, for x ∈ X, x solves (a) iff x = x⋆; reason: with the four-way equivalence this is uniqueness for each of (a)–(d)
-- source:
--   Campbell, Hey, Moallemi, Nutz, Risk-Based Auto-Deleveraging, arXiv:2603.15963v2, Theorem 2.4, p. 10

import Mathlib
import Definitions.hex_c0.hex_f7.Def_RiskBasedADL_SingleAsset
import Definitions.hex_f7.hex_56.Def_RiskBasedADL_PriceModel

open MeasureTheory

namespace RiskBasedADL

/-- **Theorem 2.4** (Minimax leverage policy; arXiv:2603.15963v2, Theorem 2.4, p. 10). Let Assumptions 2.1–2.3 hold.
For a feasible allocation `x ∈ X` the following are equivalent: (a) `x` minimizes the expected
loss (6); (b) `x` minimizes the maximal post-ADL leverage (7); (c) `x` is a threshold rule on
leverage (some `t ∈ [0, maxᵢ ℓᵢ(0)]` with `xᵢ > 0 ⟹ ℓᵢ(xᵢ) = t`, `xᵢ = 0 ⟹ ℓᵢ(0) ≤ t`);
(d) `L(x, p) ≤ L(y, p)` for all `y ∈ X`, `p ∈ ℝ`. The unique optimal allocation for (a)–(d) is the
water-filling rule `x⋆ᵢ = (qᵢ − (Eᵢ/pτ) t⋆)₊`, where the leverage threshold `t⋆ > 0` is the unique
root of `∑ᵢ (qᵢ − (Eᵢ/pτ) t)₊ = Q` (8).

**Formalization Note** "Unique root" is over all real `t`; "the unique optimal allocation" is
`x⋆ ∈ X` and, for `x ∈ X`, `x` solves (a) iff `x = x⋆` (by the equivalence, the same holds for
(b)–(d)). -/
theorem minimax_leverage_policy {n : ℕ} (M : SingleAssetModel n) (h21 : M.Assumption21) (h22 : M.Assumption22)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (pT : Ω → ℝ)
    (h23 : Assumption23 P M.pτ pT) :
    (∀ x ∈ M.feasible, List.TFAE [M.SolvesExpectedLoss P pT x, M.SolvesMinimax x,
      M.IsThresholdRule x, M.IsPointwiseMinimizer x]) ∧
    ∃ tstar : ℝ, 0 < tstar ∧ M.G tstar = M.Q ∧ (∀ t : ℝ, M.G t = M.Q → t = tstar) ∧
      M.yCap tstar ∈ M.feasible ∧
      ∀ x ∈ M.feasible, M.SolvesExpectedLoss P pT x ↔ x = M.yCap tstar := by sorry

end RiskBasedADL
