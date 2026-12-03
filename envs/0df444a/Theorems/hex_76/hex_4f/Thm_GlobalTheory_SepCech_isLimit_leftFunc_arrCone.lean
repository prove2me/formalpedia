-- Prove2me | Theorems.hex_76.hex_4f.Thm_GlobalTheory_SepCech_isLimit_leftFunc_arrCone
-- name    : GlobalTheory.SepCech.isLimit_leftFunc_arrCone
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T23:46:28.200095+00:00
-- url     : https://prove2.me/theorems/764fc729-56ba-510a-b581-2a9840b045dc
-- title:
--   Sep Cech: is Limit left Func arr Cone
-- statement:
--   The Sep Cech construction uses the is Limit left Func arr Cone property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsLimitFiniteSubextensionSpecArrowCone.lean#L7-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsLimitFiniteSubextensionSpecArrowCone.lean#L7-L10

import Mathlib
import Definitions.hex_07.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingCocone
import Definitions.hex_ef.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLimitFiniteSubextensionSpecArrowCone
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex Simplicial TensorProduct GlobalTheory.EtC
open GlobalTheory GlobalTheory.SepCech

theorem GlobalTheory.SepCech.isLimit_leftFunc_arrCone (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω]
    (hc : IsColimit (ringCocone K Ω)) :
    Nonempty (IsLimit (Arrow.leftFunc.mapCone (arrCone K Ω))) := by sorry
