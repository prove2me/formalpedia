-- Prove2me | Theorems.hex_ca.hex_03.Thm_P2M_UpperTheory_V_Cm_ofKZ___d2fe7906d6e3
-- name    : P2M_UpperTheory_V_Cm_ofKZ___d2fe7906d6e3
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-19T00:40:54.584291+00:00
-- url     : https://prove2.me/theorems/ca0326e6-6f71-5715-8a83-151a6efccedf
-- title:
--   P2 M Upper Theory V Cm of KZ   d2fe7906d6e3: P2 M Upper Theory V Cm of KZ   d2fe7906d6e3
-- statement:
--   The P2 M Upper Theory V Cm of KZ   d2fe7906d6e3 construction uses the P2 M Upper Theory V Cm of KZ   d2fe7906d6e3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/CmBridge.lean#L78-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/CmBridge.lean#L78-L81

import Definitions.hex_cb.hex_68.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ArchimedeanCompact_AutomorphicFormsLeSm
import Definitions.hex_72.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_FoundBridge
import Definitions.hex_81.hex_2a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_CmBridge
import Theorems.hex_39.hex_8d.Thm_P2M_UpperTheory_V_Fb_ofKZ___3bb43e9928ad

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

theorem P2M_UpperTheory_V_Cm_ofKZ___d2fe7906d6e3 (X : Lie E a) (ψ : smoothKZ E a) :
    ofKZ E a ((gkModule E a).ρ (lieEq E a X) ψ) = lie E a X (ofKZ E a ψ) := by sorry

alias «UpperTheory».«V».«Cm».«ofKZ_ρ» := P2M_UpperTheory_V_Cm_ofKZ___d2fe7906d6e3
