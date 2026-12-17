-- Prove2me | Theorems.hex_7d.hex_10.Thm_WastefulSignaling_lemma_2
-- name    : WastefulSignaling.lemma_2
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T20:20:46.407632+00:00
-- url     : https://prove2.me/theorems/7d10dbe4-1d86-5e09-b76b-810be123978b
-- title:
--   The lowest type's cost is strictly increasing where finite
-- statement:
--   Under Assumption 1, $a\mapsto C(a,0)$ is strictly increasing on $\{a\ge0 : C(a,0)<\infty\}$.
--
--   Differences from the source:
--   - encoding: θ̄ ∈ (0, ∞], Θ = [0, θ̄⟩, costs in ℝ≥0 ∪ {∞}, 0·∞ = 0 → θ̄ : ℝ≥0∞, Θ = typeSpace θ̄, C : ℝ → ℝ → ℝ≥0∞ (ENNReal multiplication has 0·∞ = 0), S(0) = ∞ via ENNReal rpow; reason: Lean convention; same instances
-- source:
--   Frankel and Kartik, How Wasteful is Signaling?, arXiv:2601.14454v3, Lemma 2, p. 37 (PDF p. 38)

import Mathlib
import Definitions.hex_29.hex_63.Def_WastefulSignaling_Assumption1

open Set
open scoped ENNReal

namespace WastefulSignaling

/-- **Lemma 2** (Frankel and Kartik, How Wasteful is Signaling?, arXiv:2601.14454v3,
Lemma 2, p. 37 (PDF p. 38), Supplementary Appendix G). `C(·, 0)` is strictly increasing on
`{a ≥ 0 : C(a, 0) < ∞}`.

**Formalization Note.** Under Assumption 1, the paper's standing assumption (p. 3: "We maintain
throughout the following assumption"). The cost of the lowest type is compared in `ℝ≥0∞`, where
`C(a, 0)` may be `∞`; the set is the actions `a ≥ 0` with `C(a, 0) < ∞`. -/
theorem lemma_2 (θbar : ℝ≥0∞) (V : ℝ → ℝ) (C : ℝ → ℝ → ℝ≥0∞)
    (hA1 : Assumption1 θbar V C) :
    StrictMonoOn (fun a => C a 0) {a : ℝ | 0 ≤ a ∧ C a 0 < ⊤} := by sorry

end WastefulSignaling
