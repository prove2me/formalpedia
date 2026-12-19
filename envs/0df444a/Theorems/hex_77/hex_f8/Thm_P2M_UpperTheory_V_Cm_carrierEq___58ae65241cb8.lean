-- Prove2me | Theorems.hex_77.hex_f8.Thm_P2M_UpperTheory_V_Cm_carrierEq___58ae65241cb8
-- name    : P2M_UpperTheory_V_Cm_carrierEq___58ae65241cb8
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-19T00:36:26.510668+00:00
-- url     : https://prove2.me/theorems/77f8974e-6778-5067-988b-2635d56c2ea9
-- title:
--   P2 M Upper Theory V Cm carrier Eq   58ae65241cb8: P2 M Upper Theory V Cm carrier Eq   58ae65241cb8
-- statement:
--   The P2 M Upper Theory V Cm carrier Eq   58ae65241cb8 construction uses the P2 M Upper Theory V Cm carrier Eq   58ae65241cb8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/CmBridge.lean#L139-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/CmBridge.lean#L139-L140

import Definitions.hex_cb.hex_68.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ArchimedeanCompact_AutomorphicFormsLeSm
import Definitions.hex_72.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_FoundBridge
import Definitions.hex_81.hex_2a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_CmBridge
import Theorems.hex_72.hex_b5.Thm_P2M_UpperTheory_V_Fb_carrierEq___e64b66453713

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

theorem P2M_UpperTheory_V_Cm_carrierEq___58ae65241cb8 (π : CuspSub E a) (k : Kinf E a) (ψ : carrier π) :
    carrierEq π ((toModule π).gk.σ (cptEq E a k) ψ) = π.op (.cpt k) (carrierEq π ψ) := by sorry

alias «UpperTheory».«V».«Cm».«carrierEq_σ» := P2M_UpperTheory_V_Cm_carrierEq___58ae65241cb8
