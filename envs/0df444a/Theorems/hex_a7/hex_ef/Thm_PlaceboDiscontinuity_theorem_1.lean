-- Prove2me | Theorems.hex_a7.hex_ef.Thm_PlaceboDiscontinuity_theorem_1
-- name    : PlaceboDiscontinuity.theorem_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:57:52.494507+00:00
-- url     : https://prove2.me/theorems/a7ef10b1-f034-5b93-ae01-f386c62560f6
-- title:
--   Theorem 1 — placebo identification (corrected: continuity and W ⫫ D | U at the cutoff)
-- statement:
--   Theorem 1 (pp. 18-19). Let Assumptions 1, 2, 4 (continuity on $\mathcal D(\epsilon)\cup\{d^*\}$) and 5 hold with bridges $h_+,h_-$, and let $P(W\mid D=d^*,U)=P(W\mid D=d,U)$ for $d\in\mathcal D(\epsilon)$. In a design satisfying Assumption 3 or in a sharp design, the limits $L_+=\lim_{\epsilon\downarrow0}\int h_+(\epsilon,w)\,dP(w\mid D=d^*)$ and $L_-=\lim_{\epsilon\downarrow0}\int h_-(-\epsilon,w)\,dP(w\mid D=d^*)$ exist, and: under Assumption 3, $\tau_0=(L_+-L_-)/\lim_{\epsilon\downarrow0}[E[A\mid D=d^*+\epsilon]-E[A\mid D=d^*-\epsilon]]$; in the sharp design, $\tau_0=L_+-L_-$; and if Assumption 6 also holds, $L_\pm$ are identified: every pair of bounded solutions of the observed-data equations of Lemma 3 has the same limits, so $\tau_0$ is identified.
--
--   Differences from the source:
--   - encoding: conditioning on D = d (and on U = u, Z = z) through densities, at single points including d* → a pointwise family of Markov kernels (law of U given D = d; of Z given D, U; of U given D, Z; of the noise given D, Z, U) defined for every d, with coherent disintegrations, P(u | d, z) ≪ P(u | d), measurable structural maps, and observed variables equal to the structural maps (so Assumption 2a holds by construction); reason: Mathlib's conditional expectation is only a.e.-defined and says nothing at d*; these are the paper's density-based conditional laws (Assumption 2c, p. 9)
--   - reading: independences X ⫫ V | D, U "for all d ∈ D(ε), z ∈ Z(ε)" and P(Z ∈ Z(ε) | D ∈ D(ε)) = 1 → equalities of the pointwise conditional laws for every d ∈ D(ε), z ∈ Z(ε) and every u; Z(ε) carries the law of Z given D = d, U = u for every d ∈ D(ε) and u; reason: the paper quantifies the independences pointwise over d and z; for conditional laws at points, conditional independence is equality of these laws
--   - reading: Assumption 2c (overlap): f(u) > 0 ⇒ f(a, d, z | u) > 0 → for d ∈ D(ε) the laws of U given D = d and given D = d* are mutually absolutely continuous; the treatment coordinate a is not imposed; reason: positivity of the densities near d*, including d* (p. 9), is what the proofs use to move almost-sure statements between D = d and D = d*; f(a, d, z | u) > 0 for both values of a contradicts the sharp design, where A is a function of D
--   - reading: exclusion (Assumption 2d) "almost surely" → for every d ∈ D(ε), z ∈ Z(ε) and u, almost surely in the noise given D = d, Z = z, U = u; reason: the pointwise conditional-law reading of "almost surely"
--   - reading: Assumption 3: η_a ⫫ (η_y, U) | D = d → for every u, the law of (η_y, η_a) given D = d, U = u is the product of the law of η_y given D = d, U = u and the law of η_a given D = d; reason: the pointwise form of the independence, used for each U = u in Lemma 1c and step (II) of the proof of Lemma 2 (p. 35)
--   - correction: Assumption 4: d ↦ E[Y(a, D, U, η_y) | D = d, U = u] continuous for d ∈ D(ε), which excludes d* → continuous on D(ε) ∪ {d*}, with the potential outcomes integrable there and Y(1) − Y(0) integrable given D = d*; reason: the proof of Lemma 2 (p. 36) takes the limits at d*; Remark 1 and Figure 2 say "continuous at the cutoff". Literally the statement fails: Y(1, d*, U, η_y) = 1 and Y(a, d, U, η_y) = 0 otherwise satisfies Assumption 4 with τ₀ = 1 while every observable jump is 0
--   - reading: Definition 1: "η_a does not exist" → A(d, z, u, η_a) = a(d) for a function a of d alone; reason: p. 10: "In a sharp design, A is fully determined by D"
--   - encoding: bounded solution h₊ (h₋) of Assumption 5 → a measurable h bounded for t ∈ (0, ε) (resp. (−ε, 0)), the equation holding almost surely under the law of U given D = d; reason: measurability is needed for the integrals; the bound and the almost-sure quantifier are those of Assumption 5
--   - reading: Assumption 6: for all d ∈ D(ε), z ∈ Z(ε), E{f(U) | D = d, Z = z} = 0 iff f(U) = 0 a.s. → for every d ∈ D(ε) and measurable f: if E[f(U) | D = d, Z = z] = 0 for every z ∈ Z(ε) then f(U) = 0 a.s. given D = d; reason: per single z the condition is unsatisfiable for non-degenerate U; completeness quantifies over z inside (Newey–Powell, p. 18); the converse direction is automatic
--   - encoding: E[Y | D = d, Z = z] → Y integrable given D = d, Z = z for d ∈ D(ε), z ∈ Z(ε); reason: the expectation is presupposed; this only excludes undefined cases
--   - reading: "the integrals of h₀ in the numerator are identified" → every pair of bounded measurable solutions of the observed-data equations of Lemma 3 gives the same limits; reason: identification means the numerator does not depend on which bridge consistent with the observed distribution is used
--   - correction: W ⫫ (D, Z) | U only for d ∈ D(ε) (Lemma 1b), cutoff excluded → added premise: P(W | D = d*, U = u) = P(W | D = d, U = u) for every d ∈ D(ε) and almost every u given D = d*; reason: step 1 of the proof of Theorem 1 (p. 38) applies W ⫫ D | U at d′ = d*; without it the law of W at the single point d* is unconstrained, and changing only the law of W given D = d* changes the right side of Theorem 1 but not τ₀
--   - encoding: lim_{ε↓0} … used as values → the limits are asserted to exist (Tendsto) and named; the U-wise jumps use limUnder with existence stated in the conclusion; reason: Lean convention; no instance changes
-- source:
--   arXiv:2507.12693v2, Theorem 1, p. 18

import Mathlib
import Definitions.hex_56.hex_c4.Def_PlaceboDiscontinuity_Model

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace PlaceboDiscontinuity

/-- Theorem 1 (placebo identification, pp. 18-19). Let Assumptions 1, 2, 4 (continuity read at
the cutoff) and 5 hold, with bridges `h₊, h₋`, and let the placebo outcome's law given `U` at the
cutoff be its law given `U` on `D(ε)` (used in the proof, p. 38). In a fuzzy design satisfying
Assumption 3, or in a sharp design, the limits `L₊ = lim_{ε↓0} ∫ h₊(ε, w) dP(w | D = d*)` and
`L₋ = lim_{ε↓0} ∫ h₋(−ε, w) dP(w | D = d*)` exist; under Assumption 3,
`τ₀ = (L₊ − L₋) / lim_{ε↓0}[E[A | D = d* + ε] − E[A | D = d* − ε]]`; in the sharp design
`τ₀ = L₊ − L₋`; and if in addition Assumption 6 holds, `L₊` and `L₋` are identified: every pair of
bounded solutions of the observed-data equations of Lemma 3 yields the same limits. -/
theorem theorem_1 {𝒵 𝒰 𝒲 Hy Hw Ha : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒰]
    [MeasurableSpace 𝒲] [MeasurableSpace Hy] [MeasurableSpace Hw] [MeasurableSpace Ha]
    (M : Model 𝒵 𝒰 𝒲 Hy Hw Ha) (ε : ℝ) (hε : 0 < ε)
    (Zε : Set 𝒵) (hZ : M.IsPlaceboSupport ε Zε) (h1 : M.Assumption1) (h2 : M.Assumption2 ε Zε)
    (h4 : M.Assumption4 ε) (hW : M.PlaceboOutcomeAtCutoff ε)
    (hp hm : ℝ → 𝒲 → ℝ) (hbp : M.IsBridgePlus ε hp) (hbm : M.IsBridgeMinus ε hm) :
    M.Assumption3 ε ∨ M.IsSharp ε →
      ∃ Lp Lm : ℝ,
        Tendsto (fun e => ∫ w, hp e w ∂(M.lawW_D M.dstar)) (𝓝[>] 0) (𝓝 Lp) ∧
        Tendsto (fun e => ∫ w, hm (-e) w ∂(M.lawW_D M.dstar)) (𝓝[>] 0) (𝓝 Lm) ∧
        (M.Assumption3 ε →
          Tendsto (fun e => M.EA_D (M.dstar + e) - M.EA_D (M.dstar - e)) (𝓝[>] 0) (𝓝 M.jumpA) ∧
          M.tau0 = (Lp - Lm) / M.jumpA) ∧
        (M.IsSharp ε → M.tau0 = Lp - Lm) ∧
        (M.Assumption6 ε Zε → M.ObsIntegrable ε Zε →
          ∀ hp' hm' : ℝ → 𝒲 → ℝ, M.IsObsBridgePlus ε Zε hp' → M.IsObsBridgeMinus ε Zε hm' →
            Tendsto (fun e => ∫ w, hp' e w ∂(M.lawW_D M.dstar)) (𝓝[>] 0) (𝓝 Lp) ∧
            Tendsto (fun e => ∫ w, hm' (-e) w ∂(M.lawW_D M.dstar)) (𝓝[>] 0) (𝓝 Lm)) := by sorry

end PlaceboDiscontinuity
