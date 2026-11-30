-- Prove2me | Theorems.hex_49.hex_a7.Thm_UpperTheory_Esk_KernelInverseSymmetry_nrm_pos
-- name    : UpperTheory.Esk.KernelInverseSymmetry.nrm_pos
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:28:16.731323+00:00
-- url     : https://prove2.me/theorems/49a780a5-58cc-42a9-a819-851df746547f
-- title:
--   Kernel Inverse Symmetry: nrm pos
-- statement:
--   The Kernel Inverse Symmetry construction uses the nrm pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/KernelInverseSymmetry.lean#L24-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/KernelInverseSymmetry.lean#L24-L25

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_89.hex_9c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_KernelInverseSymmetry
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
open UpperTheory UpperTheory.Esk UpperTheory.Esk.KernelInverseSymmetry
open UpperTheory.Esk
variable {F I Gf : Type} [Field F] [Group Gf] [Fintype I] (D : Dat F I Gf)

theorem UpperTheory.Esk.KernelInverseSymmetry.nrm_pos (k : I → ℕ) (z : X I) : 0 < nrm k z := by sorry
