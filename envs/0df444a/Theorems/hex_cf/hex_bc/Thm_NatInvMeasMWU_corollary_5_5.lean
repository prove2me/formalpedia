-- Prove2me | Theorems.hex_cf.hex_bc.Thm_NatInvMeasMWU_corollary_5_5
-- name    : NatInvMeasMWU.corollary_5_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:10:47.025594+00:00
-- url     : https://prove2.me/theorems/cfbc18a5-6404-5cea-b82a-e79249d42ded
-- title:
--   Corollary 5.5 — for a > 4 the support of an ergodic acim of the MWU map is a cycle of intervals
-- statement:
--   Let $a>4$, $b\in(0,1)$ and let $\mu$ be an ergodic $f_{MW}$-invariant Borel probability measure on $[0,1]$, absolutely continuous with respect to Lebesgue measure. Then the support of $\mu$ is a cycle of intervals of $f_{MW}$.
--
--   Differences from the source:
--   - reading: "absolutely continuous (ergodic) measure on [0,1]" → ergodic (hence invariant) probability measure, absolutely continuous w.r.t. Lebesgue measure; reason: Section 5, p. 10 (PDF 11); ergodicity is a hypothesis
--   - reading: b ∈ (0,1) of the Section 5 model → explicit binders 0 < b < 1; reason: standing assumption of Section 5.1
--   - reading: support (smallest closed set of full measure) → Mathlib Measure.support; reason: on [0,1] these coincide
--   - encoding: Borel measures on [0,1] and Lebesgue measure on [0,1] → measures on the subtype unitInterval = Icc 0 1, with volume the restricted Lebesgue measure; reason: same σ-algebra and same measures; f_MW is the restriction fMWI of the real formula, which maps [0,1] into itself
-- source:
--   arXiv:2607.21805v1, Corollary 5.5, p. 10 (PDF 11)

import Mathlib
import Definitions.hex_b3.hex_9d.Def_NatInvMeasMWU_Interval
import Definitions.hex_d1.hex_ef.Def_NatInvMeasMWU_MWU

set_option autoImplicit false

open MeasureTheory

namespace NatInvMeasMWU

/-- **Corollary 5.5** (arXiv:2607.21805v1, p. 10 (PDF 11)). Let `a > 4` and `b ∈ (0,1)`, and let
`μ` be an ergodic `f_MW`-invariant Borel probability measure on `[0,1]` that is absolutely
continuous with respect to Lebesgue measure. Then the support of `μ` is a cycle of intervals of
`f_MW`. -/
theorem corollary_5_5 (a b : ℝ) (ha : 4 < a) (hb0 : 0 < b) (hb1 : b < 1)
    (μ : Measure unitInterval) [IsProbabilityMeasure μ] (hac : μ ≪ volume)
    (herg : Ergodic (fMWI a b) μ) :
    IsCycleOfIntervals (fMW a b) (Subtype.val '' μ.support) := by sorry

end NatInvMeasMWU
