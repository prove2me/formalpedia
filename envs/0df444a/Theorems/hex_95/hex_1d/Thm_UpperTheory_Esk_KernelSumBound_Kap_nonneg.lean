-- Prove2me | Theorems.hex_95.hex_1d.Thm_UpperTheory_Esk_KernelSumBound_Kap_nonneg
-- name    : UpperTheory.Esk.KernelSumBound.Kap_nonneg
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T00:06:54.661177+00:00
-- url     : https://prove2.me/theorems/951d3e77-e2d9-484c-8230-1a4bc52b82a6
-- title:
--   Kernel Sum Bound: Kap nonneg
-- statement:
--   The Kernel Sum Bound construction uses the Kap nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/KernelSumBoundedProof.lean#L18-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/KernelSumBoundedProof.lean#L18-L20

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_04.hex_4c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_KernelSumBoundedProof
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal
open UpperTheory UpperTheory.Esk
open UpperTheory.Esk.KernelSumBound

theorem UpperTheory.Esk.KernelSumBound.Kap_nonneg {I : Type} [Fintype I] (k : I → ℕ) (z w : X I) : 0 ≤ Kap k z w := by sorry
