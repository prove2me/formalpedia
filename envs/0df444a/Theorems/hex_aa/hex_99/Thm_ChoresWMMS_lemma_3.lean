-- Prove2me | Theorems.hex_aa.hex_99.Thm_ChoresWMMS_lemma_3
-- name    : ChoresWMMS.lemma_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:52:01.926482+00:00
-- url     : https://prove2.me/theorems/aa995ffb-0ffd-51e8-af7d-b9d3401e6057
-- title:
--   Lemma 3 — two-agent instances attaining the ratio f(α)
-- statement:
--   For every $\alpha\ge1$ there is a two-agent instance with $w_1/w_2=\alpha$ (positive weights summing to 1, nonnegative costs, $\mathrm{WMMS}_1,\mathrm{WMMS}_2>0$) such that every allocation $(X_1,X_2)$ has $\max\{v_1(X_1)/\mathrm{WMMS}_1,\ v_2(X_2)/\mathrm{WMMS}_2\}\ge f(\alpha)$, where $f$ is the piecewise function of Theorem 6.
--
--   Differences from the source:
--   - reading: f(α), defined on p. 18 as a maximum → the piecewise function displayed in Theorem 6 (twoAgentFormula); reason: Lemmas 3 and 4 are the two halves of Theorem 6, whose formula they prove (L_1, L_2 on p. 19)
--   - encoding: ratios v_i(X_i)/WMMS_i → the instance is required to have WMMS_1, WMMS_2 > 0; reason: the ratios are meaningful only then (Lean x/0 = 0); the paper's instances I_1, I_2 have WMMS_i = w_i > 0
-- source:
--   arXiv:2510.06581v2, Lemma 3, p. 19

import Definitions.hex_68.hex_23.Def_ChoresWMMS_TwoAgent

namespace ChoresWMMS

/-- Lemma 3 (arXiv:2510.06581v2, p. 19): for every `α ≥ 1` there is a two-agent instance with
`w_1/w_2 = α` (weights summing to `1`, positive WMMS values) such that every allocation has
`max {v_1(X_1)/WMMS_1, v_2(X_2)/WMMS_2} ≥ f(α)`, `f` the piecewise function of Theorem 6. -/
theorem lemma_3 (α : ℝ) (hα : 1 ≤ α) :
    ∃ (m : ℕ) (I : Instance (Fin 2) (Fin m)),
      I.Valid ∧ I.Normalized ∧ I.w 0 = α * I.w 1 ∧ 0 < WMMS I 0 ∧ 0 < WMMS I 1 ∧
      ∀ A : Fin m → Fin 2,
        twoAgentFormula α ≤
          max (I.cost 0 (bundle A 0) / WMMS I 0) (I.cost 1 (bundle A 1) / WMMS I 1) := by sorry

end ChoresWMMS
