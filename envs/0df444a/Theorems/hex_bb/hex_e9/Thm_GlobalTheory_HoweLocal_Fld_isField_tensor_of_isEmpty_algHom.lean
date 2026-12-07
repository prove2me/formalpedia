-- Prove2me | Theorems.hex_bb.hex_e9.Thm_GlobalTheory_HoweLocal_Fld_isField_tensor_of_isEmpty_algHom
-- name    : GlobalTheory.HoweLocal.Fld.isField_tensor_of_isEmpty_algHom
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:40:52.29005+00:00
-- url     : https://prove2.me/theorems/bbe9864d-2801-524f-b3fd-dcb51570392b
-- title:
--   Fld: is Field tensor of is Empty alg Hom
-- statement:
--   The Fld construction uses the is Field tensor of is Empty alg Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsFieldTensorOfIsEmptyAlgHom.lean#L15-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsFieldTensorOfIsEmptyAlgHom.lean#L15-L48

import Mathlib
import Definitions.hex_c7.hex_48.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsFieldAdicCompletionTensorOfInert
import Definitions.hex_29.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosureUAt
import Definitions.hex_a4.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFieldTensorOfIsEmptyAlgHom
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.HoweLocal
open scoped TensorProduct Matrix
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.HoweLocal GlobalTheory.HoweLocal.Fld
open Polynomial
open scoped IntermediateField

theorem GlobalTheory.HoweLocal.Fld.isField_tensor_of_isEmpty_algHom {F K E : Type} [Field F] [Field K] [Field E]
    [Algebra F K] [Algebra F E] (h2 : Module.finrank F E = 2) (hE : IsEmpty (E →ₐ[F] K)) :
    IsField (K ⊗[F] E) := by sorry
