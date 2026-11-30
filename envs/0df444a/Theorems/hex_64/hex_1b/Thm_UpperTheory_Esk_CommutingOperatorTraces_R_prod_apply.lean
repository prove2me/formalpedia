-- Prove2me | Theorems.hex_64.hex_1b.Thm_UpperTheory_Esk_CommutingOperatorTraces_R_prod_apply
-- name    : UpperTheory.Esk.CommutingOperatorTraces.R_prod_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T00:07:57.897663+00:00
-- url     : https://prove2.me/theorems/641b8392-fa0e-423f-8cec-f11070cc1cdb
-- title:
--   Commuting Operator Traces: R prod apply
-- statement:
--   The Commuting Operator Traces construction uses the R prod apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/RSubPowApply.lean#L42-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/RSubPowApply.lean#L42-L46

import Definitions.hex_b5.hex_8d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ComplexMinusRealLineMeasureCoordinates
import Definitions.hex_a4.hex_5f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_RSubPowApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.Esk UpperTheory.Esk.CommutingOperatorTraces
open Module Module.End
variable {J V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

theorem UpperTheory.Esk.CommutingOperatorTraces.R_prod_apply (T : J → Module.End ℂ V) (hT : ∀ i j, T i * T j = T j * T i) (s : J → ℂ)
    (W : List J) (x : E T s) : (((W.map (R T hT s)).prod x : E T s) : V) = (W.map T).prod x := by sorry
