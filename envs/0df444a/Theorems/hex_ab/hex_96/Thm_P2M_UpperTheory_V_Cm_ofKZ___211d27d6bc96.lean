-- Prove2me | Theorems.hex_ab.hex_96.Thm_P2M_UpperTheory_V_Cm_ofKZ___211d27d6bc96
-- name    : P2M_UpperTheory_V_Cm_ofKZ___211d27d6bc96
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-19T00:36:29.63249+00:00
-- url     : https://prove2.me/theorems/ab966160-8ec0-568f-b855-f41c84cd4bc0
-- title:
--   P2 M Upper Theory V Cm of KZ   211d27d6bc96: P2 M Upper Theory V Cm of KZ   211d27d6bc96
-- statement:
--   The P2 M Upper Theory V Cm of KZ   211d27d6bc96 construction uses the P2 M Upper Theory V Cm of KZ   211d27d6bc96 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/CmBridge.lean#L83-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/CmBridge.lean#L83-L85

import Definitions.hex_cb.hex_68.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ArchimedeanCompact_AutomorphicFormsLeSm
import Definitions.hex_72.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_FoundBridge
import Definitions.hex_81.hex_2a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_CmBridge
import Theorems.hex_f1.hex_33.Thm_P2M_UpperTheory_V_Fb_ofKZ___82ea78409710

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

theorem P2M_UpperTheory_V_Cm_ofKZ___211d27d6bc96 (k : Kinf E a) (ψ : smoothKZ E a) :
    ofKZ E a ((gkModule E a).σ (cptEq E a k) ψ) = cptRep E a k (ofKZ E a ψ) := by sorry

alias «UpperTheory».«V».«Cm».«ofKZ_σ» := P2M_UpperTheory_V_Cm_ofKZ___211d27d6bc96
