-- Prove2me | Theorems.hex_d1.hex_a6.Thm_P2M_UpperTheory_V_Cm_ofKZ___61678868b012
-- name    : P2M_UpperTheory_V_Cm_ofKZ___61678868b012
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-19T00:36:53.925272+00:00
-- url     : https://prove2.me/theorems/d1a6a582-6187-55d5-8286-d577e290e74b
-- title:
--   P2 M Upper Theory V Cm of KZ   61678868b012: P2 M Upper Theory V Cm of KZ   61678868b012
-- statement:
--   The P2 M Upper Theory V Cm of KZ   61678868b012 construction uses the P2 M Upper Theory V Cm of KZ   61678868b012 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/CmBridge.lean#L87-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/CmBridge.lean#L87-L89

import Definitions.hex_cb.hex_68.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ArchimedeanCompact_AutomorphicFormsLeSm
import Definitions.hex_72.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_FoundBridge
import Definitions.hex_81.hex_2a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_CmBridge
import Theorems.hex_f5.hex_69.Thm_P2M_UpperTheory_V_Fb_ofKZ___6b4e50855565

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open UpperTheory UpperTheory.V UpperTheory.V.Cm
open Fb (Stab)
attribute [local instance 100] LieRing.ofAssociativeRing
variable (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ)
variable {E a}

theorem P2M_UpperTheory_V_Cm_ofKZ___61678868b012 (k : GL (Fin a) (Af E)) (ψ : smoothKZ E a) :
    ofKZ E a (finRepKZ E a k ψ) = GlobalTheory.CuspRep.finRep E a k (ofKZ E a ψ) := by sorry

alias «UpperTheory».«V».«Cm».«ofKZ_τ» := P2M_UpperTheory_V_Cm_ofKZ___61678868b012
