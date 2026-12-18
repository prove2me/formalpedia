-- Prove2me | Theorems.hex_90.hex_b5.Thm_SellSuppInfo_lemma_3
-- name    : SellSuppInfo.lemma_3
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:30:33.801593+00:00
-- url     : https://prove2.me/theorems/90b53eb1-dfe5-56c9-8cc2-0ed52d67d9ce
-- title:
--   Lemma 3 — the set of value pairs (V_L(σ), V_H(σ)) is convex
-- statement:
--   For any two signals $\pi_L,\pi_H$, the set $S=\{(V_L(\sigma),V_H(\sigma)):\sigma\in\Pi\}$, where $V_i(\sigma)=V(\sigma\mid\pi_i)$, is convex.
--
--   Differences from the source:
--   - encoding: signals as finite partitions of Ω × [0,1] into (Lebesgue) measurable messages; U(π) = Σ µ(s) u(s) with posteriors µ(ω|s) → Signal: Finset of nonempty sets with Borel-measurable sections partitioning Ω × unitInterval; U(π) = Σ_s max_a Σ_ω µ0(ω) µ(s|ω) u(a,ω), the join value (7) summed over all pairs; reason: Lean convention; µ(s)·u(s) equals the unnormalized max for µ(s) > 0, null messages and null intersections contribute 0 as in (4) and (7); a Lebesgue-measurable message agrees with a Borel one up to a null set and every value depends on messages only through the measures of their sections, so restricting to Borel messages changes no value; same instances
--   - generalization: Section 5 standing assumption U(πH) < U(πL) < Ū → any two signals πL, πH; reason: the proof (pp. 41–43) never uses the ordering; the statement specializes to the source's two types
-- source:
--   Skënderaj, Selling Supplemental Information, arXiv:2511.14103v3, Lemma 3, p. 23

import Mathlib
import Definitions.hex_58.hex_83.Def_SellSuppInfo_Model
import Definitions.hex_38.hex_55.Def_SellSuppInfo_TwoType

namespace SellSuppInfo

/-- **Lemma 3** (Skënderaj, Selling Supplemental Information, arXiv:2511.14103v3, Lemma 3,
p. 23). The set `S = {(V_L(σ), V_H(σ)) | σ ∈ Π}` of the pairs of values a supplemental signal
has to the two types is convex.

**Formalization Note.** Stated for any two signals `πL`, `πH`: the source's standing assumption
`U(πH) < U(πL) < Ū` of Section 5 is not used by the statement or its proof (pp. 41–43), and the
statement specializes to it. -/
theorem lemma_3 {Ω A : Type*} [Fintype Ω] [Fintype A] (D : DecisionProblem Ω A)
    (πL πH : Signal Ω) :
    Convex ℝ (valueSet D πL πH) := by sorry

end SellSuppInfo
