-- Prove2me | Theorems.hex_4b.hex_8d.Thm_PlaceboDiscontinuity_lemma_C_1
-- name    : PlaceboDiscontinuity.lemma_C_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:58:02.884523+00:00
-- url     : https://prove2.me/theorems/4b8d6727-35bb-59b7-ade0-a16f131a0120
-- title:
--   Lemma C.1 — independences under Assumption C.2: (A,Y) ⫫ Z | D,U and W ⫫ (D,Z) | U
-- statement:
--   Lemma C.1 (p. 45). Under Assumption C.2, for all $d\in\mathcal D(\epsilon)$, $z\in\mathcal Z(\epsilon)$: (a) $(A,Y)\perp\!\!\!\perp Z\mid D,U$; (b) $W\perp\!\!\!\perp(D,Z)\mid U$.
--
--   Differences from the source:
--   - encoding: conditioning on D = d (and on U = u, Z = z) through densities, at single points including d* → a pointwise family of Markov kernels (law of U given D = d; of Z given D, U; of U given D, Z; of the noise given D, Z, U) defined for every d, with coherent disintegrations, P(u | d, z) ≪ P(u | d), measurable structural maps, and observed variables equal to the structural maps (so Assumption 2a holds by construction); reason: Mathlib's conditional expectation is only a.e.-defined and says nothing at d*; these are the paper's density-based conditional laws (Assumption 2c, p. 9)
--   - reading: independences X ⫫ V | D, U "for all d ∈ D(ε), z ∈ Z(ε)" and P(Z ∈ Z(ε) | D ∈ D(ε)) = 1 → equalities of the pointwise conditional laws for every d ∈ D(ε), z ∈ Z(ε) and every u; Z(ε) carries the law of Z given D = d, U = u for every d ∈ D(ε) and u; reason: the paper quantifies the independences pointwise over d and z; for conditional laws at points, conditional independence is equality of these laws
--   - reading: Assumption 2c (overlap): f(u) > 0 ⇒ f(a, d, z | u) > 0 → for d ∈ D(ε) the laws of U given D = d and given D = d* are mutually absolutely continuous; the treatment coordinate a is not imposed; reason: positivity of the densities near d*, including d* (p. 9), is what the proofs use to move almost-sure statements between D = d and D = d*; f(a, d, z | u) > 0 for both values of a contradicts the sharp design, where A is a function of D
--   - reading: exclusion (Assumption 2d) "almost surely" → for every d ∈ D(ε), z ∈ Z(ε) and u, almost surely in the noise given D = d, Z = z, U = u; reason: the pointwise conditional-law reading of "almost surely"
-- source:
--   arXiv:2507.12693v2, Lemma C.1, p. 45

import Mathlib
import Definitions.hex_56.hex_c4.Def_PlaceboDiscontinuity_Model

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace PlaceboDiscontinuity

/-- Lemma C.1 (necessary independences, p. 45). Assumption C.2 implies, for every `d ∈ D(ε)`,
`z ∈ Z(ε)`: (a) `(A, Y) ⫫ Z | D, U`; (b) `W ⫫ (D, Z) | U`. -/
theorem lemma_C_1 {𝒵 𝒰 𝒲 Hy Hw Ha : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒰]
    [MeasurableSpace 𝒲] [MeasurableSpace Hy] [MeasurableSpace Hw] [MeasurableSpace Ha]
    (M : Model 𝒵 𝒰 𝒲 Hy Hw Ha) (ε : ℝ) (hε : 0 < ε)
    (Zε : Set 𝒵) (hZ : M.IsPlaceboSupport ε Zε) (hC2 : M.AssumptionC2 ε Zε) :
    M.AYIndepZ ε Zε ∧ M.WIndepDZ ε Zε := by sorry

end PlaceboDiscontinuity
