-- Prove2me | Theorems.hex_a6.hex_32.Thm_UpperTheory_Esk_KernelLevelTransform_cont
-- name    : UpperTheory.Esk.KernelLevelTransform.cont
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T00:05:44.07545+00:00
-- url     : https://prove2.me/theorems/a63253bb-59eb-415e-b0ed-8dac8126009a
-- title:
--   Kernel Level Transform: cont
-- statement:
--   The Kernel Level Transform construction uses the cont property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/AutomorphyFactorScalarMatrix.lean#L299-L306
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/AutomorphyFactorScalarMatrix.lean#L299-L306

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

theorem UpperTheory.Esk.KernelLevelTransform.cont (hD : D.Ax) (hB : B1b) (hC : B1c) (hS : KapSum) (hI : KapInt) (k : I → ℕ) (hk : ∀ v, 4 ≤ k v) (y : D.Y) (x : Gf) :
    Continuous fun z => D.Kern k y (z, x) := by sorry
