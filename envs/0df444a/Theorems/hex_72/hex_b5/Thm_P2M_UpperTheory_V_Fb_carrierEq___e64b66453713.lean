-- Prove2me | Theorems.hex_72.hex_b5.Thm_P2M_UpperTheory_V_Fb_carrierEq___e64b66453713
-- name    : P2M_UpperTheory_V_Fb_carrierEq___e64b66453713
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-19T00:31:53.275827+00:00
-- url     : https://prove2.me/theorems/72b5d73a-8b61-5692-9d1a-88e47c1e0c3f
-- title:
--   P2 M Upper Theory V Fb carrier Eq   e64b66453713: P2 M Upper Theory V Fb carrier Eq   e64b66453713
-- statement:
--   The P2 M Upper Theory V Fb carrier Eq   e64b66453713 construction uses the P2 M Upper Theory V Fb carrier Eq   e64b66453713 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/FoundBridge.lean#L163-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/FoundBridge.lean#L163-L164

import Definitions.hex_39.hex_94.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SiegelHeights_AutomorphicFormsLeSm
import Definitions.hex_7b.hex_99.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_CuspidalRep
import Definitions.hex_72.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_FoundBridge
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
open UpperTheory UpperTheory.V UpperTheory.V.Fb
attribute [local instance 100] LieRing.ofAssociativeRing
variable (E : Type) [Field E] [NumberField E] [IsTotallyReal E] (a : ℕ)
variable {E a}

theorem P2M_UpperTheory_V_Fb_carrierEq___e64b66453713 (π : TR.CuspSub E a) (k : TR.Kinf E a) (ψ : carrier π) :
    carrierEq π ((toModule π).gk.σ (cptEq E a k) ψ) = π.op (.cpt k) (carrierEq π ψ) := by sorry

alias «UpperTheory».«V».«Fb».«carrierEq_σ» := P2M_UpperTheory_V_Fb_carrierEq___e64b66453713
