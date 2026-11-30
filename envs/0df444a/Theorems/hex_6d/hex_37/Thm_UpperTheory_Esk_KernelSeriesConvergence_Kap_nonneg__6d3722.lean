-- Prove2me | Theorems.hex_6d.hex_37.Thm_UpperTheory_Esk_KernelSeriesConvergence_Kap_nonneg__6d3722
-- name    : UpperTheory.Esk.KernelSeriesConvergence.Kap_nonneg
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T00:06:01.003412+00:00
-- url     : https://prove2.me/theorems/6d37222a-f612-4aed-8d1c-c24e121f81d6
-- title:
--   Kernel Series Convergence: Kap nonneg
-- statement:
--   The Kernel Series Convergence construction uses the Kap nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/KernelSeriesConvergesProof.lean#L21-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/KernelSeriesConvergesProof.lean#L21-L22

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_ae.hex_d3.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_KernelSeriesConvergesProof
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
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk UpperTheory.Esk.KernelSeriesConvergence
open UpperTheory.Esk
variable {F I Gf : Type} [Field F] [Group Gf] [Fintype I]

theorem UpperTheory.Esk.KernelSeriesConvergence.Kap_nonneg (k : I → ℕ) (z w : X I) : 0 ≤ Kap k z w := by sorry
