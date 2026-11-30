-- Prove2me | Theorems.hex_d6.hex_f6.Thm_OAI_SphericalPerceptronFreeEnergy_source_zeroField_original_compare
-- name    : OAI.SphericalPerceptronFreeEnergy.source_zeroField_original_compare
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-10-27T22:16:43.160626+00:00
-- url     : https://prove2.me/theorems/d6f6ba2e-b070-4916-8490-548fe53a5cd0
-- title:
--   OAI.SphericalPerceptronFreeEnergy.source_zeroField_original_compare: intermediate lemma from OpenAI, Spherical perceptron free energy (OpenAI result family 222)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.SphericalPerceptronFreeEnergy.main`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *Spherical perceptron free energy (OpenAI result family 222)*, OpenAI Math Release, September 24, 2026, result family 222, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.SphericalPerceptronFreeEnergy.source_zeroField_original_compare` of [lean/OAI/Probability/Perceptron/Variational/UpperContact.lean](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Probability/Perceptron/Variational/UpperContact.lean) at commit adc7f12, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.SphericalPerceptronFreeEnergy`, with `open MeasureTheory ProbabilityTheory Filter Set`, `open scoped Topology ENNReal NNReal BigOperators BoundedContinuousFunction`):
--
--   ```lean
--   lemma source_zeroField_original_compare (n k : ℕ) (f : ℝ →ᵇ ℝ)
--       (p d : Fin (n+1)→ℕ) (z : Fin k→ℝ) (hz : StrictMono z)
--       (hz0 : ∀ i, 0<z i) (hz1 : ∀ i, z i<1) (α : ℝ≥0) :
--       expectedPressure (α:ℝ) 1 f (n+1) ≤
--         sourceExpectedPressure n k f p d (fun _ => 0) z α (fun _ => 3/2)+
--         8*perturbationScale (n+1)^2+‖f‖/(n+1:ℕ)*(Real.sqrt ((n+1:ℕ)*(α:ℝ))+1)
--   ```
--
--   **Definitions.** The statement is written with `OAI.SphericalPerceptronFreeEnergy.perturbationScale` (definitions bundle `OAIQ61Pf000` of this split); `OAI.SphericalPerceptronFreeEnergy.sourceExpectedPressure` (definitions bundle `OAIQ61Pf002` of this split); `OAI.SphericalPerceptronFreeEnergy.expectedPressure` (the published bundle `Def_PerceptronFreeEnergy`).
--
--   **Used by.** The proof of `OAI.SphericalPerceptronFreeEnergy.main` of this split imports it.
-- source:
--   OpenAI, Spherical perceptron free energy (OpenAI result family 222), OpenAI Math Release, September 24, 2026, https://github.com/openai/math (result family 222; paper: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/ComparatorChallenges/PerceptronFreeEnergy.lean; Apache License 2.0); Lean: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Probability/Perceptron/Variational/UpperContact.lean (declaration OAI.SphericalPerceptronFreeEnergy.source_zeroField_original_compare)

import Mathlib
import Definitions.hex_53.hex_fa.Def_PerceptronFreeEnergy
import Definitions.hex_32.hex_13.Def_OAIQ61Pf002

section

attribute [-instance] _root_.OAI.SphericalPerceptronFreeEnergy.cavityIndexMeasurableSingleton _root_.OAI.SphericalPerceptronFreeEnergy.finiteSigmaMeasurableSingleton _root_.OAI.SphericalPerceptronFreeEnergy.indexedInfiniteLeafMeasure_probability _root_.OAI.SphericalPerceptronFreeEnergy.instIsMarkovKernelProdCarrierIndexedCascadeBaseIndexedCascadeMarksIndexedLeafIndexedTerminalBaseKernel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal BigOperators BoundedContinuousFunction
namespace SphericalPerceptronFreeEnergy

lemma source_zeroField_original_compare (n k : ℕ) (f : ℝ →ᵇ ℝ)
    (p d : Fin (n+1)→ℕ) (z : Fin k→ℝ) (hz : StrictMono z)
    (hz0 : ∀ i, 0<z i) (hz1 : ∀ i, z i<1) (α : ℝ≥0) :
    expectedPressure (α:ℝ) 1 f (n+1) ≤
      sourceExpectedPressure n k f p d (fun _ => 0) z α (fun _ => 3/2)+
      8*perturbationScale (n+1)^2+‖f‖/(n+1:ℕ)*(Real.sqrt ((n+1:ℕ)*(α:ℝ))+1) := by
  sorry

end SphericalPerceptronFreeEnergy
end

end OAI
end
