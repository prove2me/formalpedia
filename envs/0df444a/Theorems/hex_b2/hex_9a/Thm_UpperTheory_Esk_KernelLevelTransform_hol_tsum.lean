-- Prove2me | Theorems.hex_b2.hex_9a.Thm_UpperTheory_Esk_KernelLevelTransform_hol_tsum
-- name    : UpperTheory.Esk.KernelLevelTransform.hol_tsum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T00:05:48.294211+00:00
-- url     : https://prove2.me/theorems/b29aa42d-25ad-5bed-a4b5-e882d4297832
-- title:
--   Kernel Level Transform: hol tsum
-- statement:
--   The Kernel Level Transform construction uses the hol tsum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/AutomorphyFactorScalarMatrix.lean#L321-L343
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/AutomorphyFactorScalarMatrix.lean#L321-L343

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_26.hex_4e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_AutomorphyFactorScalarMatrix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk UpperTheory.Esk.KernelLevelTransform
open UpperTheory.Esk Classical
set_option linter.unusedSectionVars false
variable {F I Gf : Type} [Field F] [Group Gf] [Fintype I] (D : Dat F I Gf)

theorem UpperTheory.Esk.KernelLevelTransform.hol_tsum {ι : Type} (f : ι → P → ℂ) (hf : ∀ i, Hol1 (f i))
    (hloc : ∀ t₀ : P, ∃ U : Set P, IsOpen U ∧ t₀ ∈ U ∧ ∃ u : ι → ℝ, Summable u ∧ ∀ i, ∀ t ∈ U, ‖f i t‖ ≤ u i) :
    Hol1 fun t => ∑' i, f i t := by sorry
