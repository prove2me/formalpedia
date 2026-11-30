-- Prove2me | Theorems.hex_c9.hex_8e.Thm_UpperTheory_Esk_KernelLevelTransform_tm_lev
-- name    : UpperTheory.Esk.KernelLevelTransform.tm_lev
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T00:06:37.522742+00:00
-- url     : https://prove2.me/theorems/c98ef484-1c29-467d-8540-1e72b9e09c45
-- title:
--   Kernel Level Transform: tm lev
-- statement:
--   The Kernel Level Transform construction uses the tm lev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/AutomorphyFactorScalarMatrix.lean#L150-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/AutomorphyFactorScalarMatrix.lean#L150-L154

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

theorem UpperTheory.Esk.KernelLevelTransform.tm_lev (k : I → ℕ) (ω : D.Om) (w : X I) (g : GL (Fin 2) F) (z : X I) (x : Gf) (h : D.H) :
    tm D k ω w (z, x * h) g = D.χ h * tm D k ω w (z, x) g := by sorry
