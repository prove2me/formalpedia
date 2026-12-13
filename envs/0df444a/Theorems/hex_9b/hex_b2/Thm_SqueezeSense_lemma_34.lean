-- Prove2me | Theorems.hex_9b.hex_b2.Thm_SqueezeSense_lemma_34
-- name    : SqueezeSense.lemma_34
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:38:54.275768+00:00
-- url     : https://prove2.me/theorems/9bb296f7-d860-5bf0-9212-e45599ed1a8b
-- title:
--   Lemma 34 — uniform bound on the average $L^1$ norm of the Walsh coefficients
-- statement:
--   For a node $u$ of the $T$-time tree with $t=\tau(u)\ge2$,
--   $$\mathbb E_{\sigma\neq0}\big\|A^{(u)}_\sigma\big\|_1\le\exp\Big(-\tfrac13e^{-5z^2/2}\Big).$$
--
--   Differences from the source:
--   - encoding: a node u of the T-time tree with τ(u) = t ≥ 2 and its local laws → arbitrary rotation coefficients a, b ∈ ℝ^t with a_j² + b_j² ≤ 1 (the data of such a node) and the local laws they define; reason: the local quantities of such a node depend only on (t, a, b)
--   - encoding: ‖·‖₁, ‖·‖₂ on ℝ² → Mathlib eLpNorm with p = 1, 2 for Lebesgue measure on ℝ² (values in ℝ≥0∞); reason: same norms
-- source:
--   arXiv:2609.38678v1, Lemma 34, p. 78

import Mathlib
import Definitions.hex_f5.hex_b8.Def_SqueezeSense_Basic
import Definitions.hex_13.hex_d4.Def_SqueezeSense_Signal
import Definitions.hex_9e.hex_c9.Def_SqueezeSense_Simplified

open MeasureTheory ProbabilityTheory

namespace SqueezeSense

/-- Lemma 34: for a node `u` with `t = τ(u) ≥ 2`, `E_{σ≠0} ‖A_σ^{(u)}‖₁ ≤ exp(-(1/3) e^{-5z²/2})`. -/
theorem lemma_34 (z : ℝ) (hz : 1 ≤ z) (t : ℕ) (ht : 2 ≤ t) (a b : Fin t → ℝ) (hab : ∀ j, a j ^ 2 + b j ^ 2 ≤ 1) :
    avgNonzero (T := t) (fun σ => eLpNorm (walsh (pParity (vz z) a b) σ) 1 volume) ≤
      ENNReal.ofReal (Real.exp (-(1 / 3) * Real.exp (-5 * z ^ 2 / 2))) := by sorry

end SqueezeSense
