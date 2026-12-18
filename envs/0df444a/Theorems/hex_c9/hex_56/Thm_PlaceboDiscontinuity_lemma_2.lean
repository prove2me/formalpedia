-- Prove2me | Theorems.hex_c9.hex_56.Thm_PlaceboDiscontinuity_lemma_2
-- name    : PlaceboDiscontinuity.lemma_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:57:45.847137+00:00
-- url     : https://prove2.me/theorems/c956e8bf-2fc9-50a3-b46b-ff9f8e07350f
-- title:
--   Lemma 2 — τ₀ as the averaged U-conditional discontinuity (corrected: continuity at the cutoff)
-- statement:
--   Lemma 2 (p. 15). Under Assumptions 1, 2, 3 and 4, for every $u$ the jump $\lim_{\epsilon\downarrow0}(E[Y\mid D=d^*+\epsilon,U=u]-E[Y\mid D=d^*-\epsilon,U=u])$ exists and $\tau_0=E[\lim_{\epsilon\downarrow0}(E[Y\mid d^*+\epsilon,U]-E[Y\mid d^*-\epsilon,U])\mid D=d^*]\,/\,\lim_{\epsilon\downarrow0}(E[A\mid D=d^*+\epsilon]-E[A\mid D=d^*-\epsilon])$. In a sharp design, under Assumptions 1, 2 and 4, the jumps exist and $\tau_0=E[\lim_{\epsilon\downarrow0}(E[Y\mid d^*+\epsilon,U]-E[Y\mid d^*-\epsilon,U])\mid D=d^*]$. Assumption 4 is continuity on $\mathcal D(\epsilon)\cup\{d^*\}$.
--
--   Differences from the source:
--   - encoding: conditioning on D = d (and on U = u, Z = z) through densities, at single points including d* → a pointwise family of Markov kernels (law of U given D = d; of Z given D, U; of U given D, Z; of the noise given D, Z, U) defined for every d, with coherent disintegrations, P(u | d, z) ≪ P(u | d), measurable structural maps, and observed variables equal to the structural maps (so Assumption 2a holds by construction); reason: Mathlib's conditional expectation is only a.e.-defined and says nothing at d*; these are the paper's density-based conditional laws (Assumption 2c, p. 9)
--   - reading: independences X ⫫ V | D, U "for all d ∈ D(ε), z ∈ Z(ε)" and P(Z ∈ Z(ε) | D ∈ D(ε)) = 1 → equalities of the pointwise conditional laws for every d ∈ D(ε), z ∈ Z(ε) and every u; Z(ε) carries the law of Z given D = d, U = u for every d ∈ D(ε) and u; reason: the paper quantifies the independences pointwise over d and z; for conditional laws at points, conditional independence is equality of these laws
--   - reading: Assumption 2c (overlap): f(u) > 0 ⇒ f(a, d, z | u) > 0 → for d ∈ D(ε) the laws of U given D = d and given D = d* are mutually absolutely continuous; the treatment coordinate a is not imposed; reason: positivity of the densities near d*, including d* (p. 9), is what the proofs use to move almost-sure statements between D = d and D = d*; f(a, d, z | u) > 0 for both values of a contradicts the sharp design, where A is a function of D
--   - reading: exclusion (Assumption 2d) "almost surely" → for every d ∈ D(ε), z ∈ Z(ε) and u, almost surely in the noise given D = d, Z = z, U = u; reason: the pointwise conditional-law reading of "almost surely"
--   - reading: Assumption 3: η_a ⫫ (η_y, U) | D = d → for every u, the law of (η_y, η_a) given D = d, U = u is the product of the law of η_y given D = d, U = u and the law of η_a given D = d; reason: the pointwise form of the independence, used for each U = u in Lemma 1c and step (II) of the proof of Lemma 2 (p. 35)
--   - correction: Assumption 4: d ↦ E[Y(a, D, U, η_y) | D = d, U = u] continuous for d ∈ D(ε), which excludes d* → continuous on D(ε) ∪ {d*}, with the potential outcomes integrable there and Y(1) − Y(0) integrable given D = d*; reason: the proof of Lemma 2 (p. 36) takes the limits at d*; Remark 1 and Figure 2 say "continuous at the cutoff". Literally the statement fails: Y(1, d*, U, η_y) = 1 and Y(a, d, U, η_y) = 0 otherwise satisfies Assumption 4 with τ₀ = 1 while every observable jump is 0
--   - reading: Definition 1: "η_a does not exist" → A(d, z, u, η_a) = a(d) for a function a of d alone; reason: p. 10: "In a sharp design, A is fully determined by D"
--   - encoding: lim_{ε↓0} … used as values → the limits are asserted to exist (Tendsto) and named; the U-wise jumps use limUnder with existence stated in the conclusion; reason: Lean convention; no instance changes
--   - generalization: first clause "under a fuzzy design" → no restriction to non-sharp designs; reason: the formula holds in every design satisfying Assumptions 1-4 (in a sharp design the denominator is 1), so it specializes to the fuzzy case
-- source:
--   arXiv:2507.12693v2, Lemma 2, p. 15

import Mathlib
import Definitions.hex_56.hex_c4.Def_PlaceboDiscontinuity_Model

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace PlaceboDiscontinuity

/-- Lemma 2 (limit, p. 15). Under Assumptions 1, 2, 3 and 4 (continuity read at the cutoff),
for every `u` the jump `lim_{ε↓0}(E[Y | D = d* + ε, U = u] − E[Y | D = d* − ε, U = u])` exists and
`τ₀ = E[lim_{ε↓0}(E[Y | d* + ε, U] − E[Y | d* − ε, U]) | D = d*] / lim_{ε↓0}(E[A | d* + ε] − E[A | d* − ε])`.
In a sharp design, under Assumptions 1, 2 and 4, the jumps exist and
`τ₀ = E[lim_{ε↓0}(E[Y | d* + ε, U] − E[Y | d* − ε, U]) | D = d*]`. -/
theorem lemma_2 {𝒵 𝒰 𝒲 Hy Hw Ha : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒰]
    [MeasurableSpace 𝒲] [MeasurableSpace Hy] [MeasurableSpace Hw] [MeasurableSpace Ha]
    (M : Model 𝒵 𝒰 𝒲 Hy Hw Ha) (ε : ℝ) (hε : 0 < ε)
    (Zε : Set 𝒵) (hZ : M.IsPlaceboSupport ε Zε) (h1 : M.Assumption1) (h2 : M.Assumption2 ε Zε)
    (h4 : M.Assumption4 ε) :
    (M.Assumption3 ε →
      (∀ u, ∃ L, Tendsto (fun e => M.EY_DU (M.dstar + e) u - M.EY_DU (M.dstar - e) u)
        (𝓝[>] 0) (𝓝 L)) ∧
      M.tau0 = (∫ u, M.jumpY_U u ∂(M.lawU M.dstar)) / M.jumpA) ∧
    (M.IsSharp ε →
      (∀ u, ∃ L, Tendsto (fun e => M.EY_DU (M.dstar + e) u - M.EY_DU (M.dstar - e) u)
        (𝓝[>] 0) (𝓝 L)) ∧
      M.tau0 = ∫ u, M.jumpY_U u ∂(M.lawU M.dstar)) := by sorry

end PlaceboDiscontinuity
