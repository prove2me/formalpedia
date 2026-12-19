-- Prove2me | Theorems.hex_65.hex_ef.Thm_UpperTheory_V_Cm_isCuspForm_act
-- name    : UpperTheory.V.Cm.isCuspForm_act
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-19T00:45:49.894063+00:00
-- url     : https://prove2.me/theorems/65ef3609-ae80-5e59-9168-03638a0a1ea4
-- title:
--   Cm: is Cusp Form act
-- statement:
--   The Cm construction uses the is Cusp Form act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/CmBridge.lean#L58-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/CmBridge.lean#L58-L59

import Definitions.hex_cb.hex_68.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ArchimedeanCompact_AutomorphicFormsLeSm
import Definitions.hex_72.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_FoundBridge
import Definitions.hex_81.hex_2a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_CmBridge
import Theorems.hex_f8.hex_05.Thm_UpperTheory_V_Fb_isCuspForm_act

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

theorem UpperTheory.V.Cm.isCuspForm_act (o : Op E a) {φ : Sm E a} (h : GlobalTheory.CuspRep.IsCuspForm φ) : GlobalTheory.CuspRep.IsCuspForm (act o φ) := by sorry
