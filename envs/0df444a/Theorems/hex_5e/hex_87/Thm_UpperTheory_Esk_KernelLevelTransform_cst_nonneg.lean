-- Prove2me | Theorems.hex_5e.hex_87.Thm_UpperTheory_Esk_KernelLevelTransform_cst_nonneg
-- name    : UpperTheory.Esk.KernelLevelTransform.cst_nonneg
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:31:49.793102+00:00
-- url     : https://prove2.me/theorems/5e87116b-498b-422a-b47f-1b617474d352
-- title:
--   Kernel Level Transform: cst nonneg
-- statement:
--   The Kernel Level Transform construction uses the cst nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/AutomorphyFactorScalarMatrix.lean#L158-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/AutomorphyFactorScalarMatrix.lean#L158-L161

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

theorem UpperTheory.Esk.KernelLevelTransform.cst_nonneg (k : I → ℕ) (hk : ∀ v, 1 ≤ k v) : 0 ≤ cst k := by sorry
