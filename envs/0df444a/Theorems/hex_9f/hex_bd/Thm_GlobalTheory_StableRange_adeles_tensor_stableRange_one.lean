-- Prove2me | Theorems.hex_9f.hex_bd.Thm_GlobalTheory_StableRange_adeles_tensor_stableRange_one
-- name    : GlobalTheory.StableRange.adeles_tensor_stableRange_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T21:12:34.484143+00:00
-- url     : https://prove2.me/theorems/9fbd8dfe-7980-5f09-ae39-c799f846c04f
-- title:
--   Stable Range: adeles tensor stable Range one
-- statement:
--   The Stable Range construction uses the adeles tensor stable Range one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExtensionAdelesStableRangeOne.lean#L12-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExtensionAdelesStableRangeOne.lean#L12-L17

import Mathlib
import Definitions.hex_9d.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_StableRangeOneAdelesCmField
import Definitions.hex_d3.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReindexDblIncM
import Definitions.hex_4e.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagrInt
import Definitions.hex_55.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtensionAdelesStableRangeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF
open GlobalTheory GlobalTheory.StableRange

theorem GlobalTheory.StableRange.adeles_tensor_stableRange_one : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (a b : AF F ⊗[F] E),
    IsCoprime a b → ∃ t : AF F ⊗[F] E, IsUnit (a + t * b) := by sorry
