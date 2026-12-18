-- Prove2me | Theorems.hex_7e.hex_43.Thm_DoubleDiagonal_corollary_1
-- name    : DoubleDiagonal.corollary_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:37:12.938261+00:00
-- url     : https://prove2.me/theorems/7e43e6db-3958-5896-8b5a-185980c6d98f
-- title:
--   Corollary 1 — explicit threshold at α_L = 1/2 (corrected: a ≠ a*)
-- statement:
--   Under Assumption 2 with $\alpha_L=1/2$: $a^*(1/2)=4/3+8\sqrt7/21\approx2.34$, and for every $a>0$ with $a\ne a^*(1/2)$, DD has lower absolute bias than TSRN for all sufficiently small $\varepsilon>0$ (i.e. $\exists\delta>0\ \forall\varepsilon\in(0,\delta)$, $|\mathrm{Bias}_{DD}(\varepsilon)|<|\mathrm{Bias}_{TSRN}(\varepsilon)|$) if and only if $a<a^*(1/2)$.
--
--   Differences from the source:
--   - correction: for α_L = 1/2 and small ε > 0, DD has lower bias than TSRN if and only if a < a* (all a > 0) → the equivalence for every a > 0 with a ≠ a*(1/2); reason: at a = a*(1/2) the only-if direction fails: Theorem 4 says nothing where Ψ = 0, and 40-digit numerics give |Bias_DD(ε)| < |Bias_TSRN(ε)| at a = a* for ε = 0.001, 0.01, 0.1 (5.5722e-4 < 5.6154e-4 at ε = 0.01), so DD has lower bias while a < a* is false; see DISPROOF.md
--   - reading: "DD has lower bias than TSRN" for small ε > 0 → ∃ δ > 0, ∀ ε ∈ (0, δ), |Bias_DD(ε)| < |Bias_TSRN(ε)|; reason: §7.4 compares absolute biases for all sufficiently small ε
--   - encoding: a*(α_L), the unique zero of Ψ(·, α_L) on (0, ∞) → thresholdA α_L, a chosen a > 0 with Ψ(a, α_L) = 0 (Classical.epsilon); reason: Theorem 4 proves the zero exists and is unique, so the choice is the paper's a*(α_L)
--   - encoding: the steady state (asserted unique in §3.3, used in §A.5) → a chosen solution (Classical.epsilon) of the steady-state equations in the physical range; reason: Lean needs one value; it is the paper's steady state whenever that is unique, as the paper asserts
-- source:
--   arXiv:2610.41294v1, Corollary 1, p. 13 (PDF 13)

import Mathlib
import Definitions.hex_19.hex_12.Def_DoubleDiagonal_Threshold

namespace DoubleDiagonal

/-- Corollary 1 (arXiv:2610.41294v1, p. 13), with the boundary case corrected.  For
`α_L = 1/2` the threshold is `a* = 4/3 + 8√7/21`, and for every outside option `a > 0` other
than `a*`: DD has lower absolute bias than TSRN for all sufficiently small `ε > 0` if and only
if `a < a*`.  (The printed equivalence also covers `a = a*`, where its "only if" direction
fails; see the item's differences.) -/
theorem corollary_1 :
    thresholdA (1 / 2) = 4 / 3 + 8 * Real.sqrt 7 / 21 ∧
    ∀ a : ℝ, 0 < a → a ≠ thresholdA (1 / 2) →
      ((∃ δ > 0, ∀ ε ∈ Set.Ioo 0 δ, |biasDD a (1 / 2) ε| < |biasTSRN a (1 / 2) ε|) ↔
        a < thresholdA (1 / 2)) := by sorry

end DoubleDiagonal
