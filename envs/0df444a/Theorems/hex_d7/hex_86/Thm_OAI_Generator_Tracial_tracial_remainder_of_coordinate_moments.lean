-- Prove2me | Theorems.hex_d7.hex_86.Thm_OAI_Generator_Tracial_tracial_remainder_of_coordinate_moments
-- name    : OAI.Generator.Tracial.tracial_remainder_of_coordinate_moments
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-10-30T10:03:04.705046+00:00
-- url     : https://prove2.me/theorems/d786d29c-7d96-4347-9ce1-c083299fde6c
-- title:
--   OAI.Generator.Tracial.tracial_remainder_of_coordinate_moments: intermediate lemma from OpenAI, Relative generation and the generator problem for finite factors
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.Generator.single_generation_of_II1_separable_predual`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *Relative generation and the generator problem for finite factors*, OpenAI Math Release, September 23, 2026, result family 296, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.Generator.Tracial.tracial_remainder_of_coordinate_moments` of [lean/OAI/Analysis/FactorGeneration/CoordinatePerturbation.lean](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Analysis/FactorGeneration/CoordinatePerturbation.lean) at commit adc7f12, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.Generator.Tracial`, with `open Filter`, `open scoped Topology`, `open UltrapowerBridge`):
--
--   ```lean
--   theorem tracial_remainder_of_coordinate_moments (n : ℕ) (hn : 0 < n)
--       (Φ : MonoidAlgebra ℂ (FreeGroup (PrefixLabel n)) →ₐ[ℂ] Sequences M)
--       (hmom : ∀ g h : FreeGroup (PrefixLabel n),
--         Tendsto (fun k => τ.trace (star (Φ (MonoidAlgebra.single g 1) k)*
--           Φ (MonoidAlgebra.single h 1) k)) (ω : Filter ℕ)
--           (𝓝 (if g = h then 1 else 0)))
--       (α : ℝ) (hα : 0 < α) (hhalf : α < 1/2) :
--       ‖sequenceQuotient τ ω (remainderSequence n α Φ)‖ ≤ 4*α^2/(1-2*α)
--   ```
--
--   **Definitions.** The statement is written with `OAI.UltrapowerBridge.Bounded`, `OAI.UltrapowerBridge.TracialRepresentation`, `OAI.UltrapowerBridge.instStarTracialQuotient`, `OAI.UltrapowerBridge.traceCongruence` and `OAI.UltrapowerBridge.TracialRepresentation.trace` (definitions bundle `OAIQ11Fg000` of this split); `OAI.Generator.PrefixLabel` (definitions bundle `OAIQ11Fg001` of this split); `OAI.Generator.Tracial.Sequences` (definitions bundle `OAIQ11Fg002` of this split); `OAI.Generator.Tracial.Q` (definitions bundle `OAIQ11Fg007` of this split); `OAI.Generator.Tracial.quotientNormedAddCommGroup` and `OAI.Generator.Tracial.sequenceQuotient` (definitions bundle `OAIQ11Fg011` of this split); `OAI.Generator.Tracial.remainderSequence` (definitions bundle `OAIQ11Fg014` of this split).
--
--   **Used by.** The proof of `OAI.Generator.Tracial.SuccessiveCoordinateHaar.perturbation_remainder` of this split imports it.
-- source:
--   OpenAI, Relative generation and the generator problem for finite factors, OpenAI Math Release, September 23, 2026, https://github.com/openai/math (result family 296; paper: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Relative-generation-and-the-generator-problem-for-finite-factors-September-23-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Analysis/FactorGeneration/CoordinatePerturbation.lean (declaration OAI.Generator.Tracial.tracial_remainder_of_coordinate_moments)

import Mathlib
import Lean.Elab.Tactic.Omega
import Definitions.hex_35.hex_8a.Def_OAIQ11Fg014

section

attribute [-instance] _root_.OAI.Generator.Tracial.algebraDualNormed _root_.OAI.Generator.Tracial.cyclicPredual_complete _root_.OAI.Generator.Tracial.cyclicPredual_normed _root_.OAI.Generator.Tracial.cyclicPredual_normedSpace _root_.OAI.Generator.Tracial.functionalSubspaceNormed _root_.OAI.Generator.Tracial.functionalSubspaceNormedSpace _root_.OAI.Generator.Tracial.functionalSubspaceWeakLocallyConvex _root_.OAI.Generator.Tracial.predualWeakScalarTower _root_.OAI.Generator.Tracial.projectionOrbitClosure_complete _root_.OAI.Generator.predualAlgebraDualNormed
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
attribute [-instance] OAI.closedSubmoduleNormedAddCommGroup OAI.closedSubmoduleNormedSpace OAI.closedSubmoduleInner OAI.vonNeumannToStarSubalgebraIsClosed

namespace OAI

noncomputable section

namespace Generator.Tracial

section

open Filter
open scoped Topology
attribute [local instance] Classical.propDecidable Classical.decEq
open UltrapowerBridge
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M : VonNeumannAlgebra H} (τ : TracialRepresentation M) (ω : Ultrafilter ℕ)

theorem tracial_remainder_of_coordinate_moments (n : ℕ) (hn : 0 < n)
    (Φ : MonoidAlgebra ℂ (FreeGroup (PrefixLabel n)) →ₐ[ℂ] Sequences M)
    (hmom : ∀ g h : FreeGroup (PrefixLabel n),
      Tendsto (fun k => τ.trace (star (Φ (MonoidAlgebra.single g 1) k)*
        Φ (MonoidAlgebra.single h 1) k)) (ω : Filter ℕ)
        (𝓝 (if g = h then 1 else 0)))
    (α : ℝ) (hα : 0 < α) (hhalf : α < 1/2) :
    ‖sequenceQuotient τ ω (remainderSequence n α Φ)‖ ≤ 4*α^2/(1-2*α) := by
  sorry

end

attribute [local instance] Classical.propDecidable Classical.decEq
open UltrapowerBridge
open scoped BigOperators

end Generator.Tracial

end

end OAI
end
