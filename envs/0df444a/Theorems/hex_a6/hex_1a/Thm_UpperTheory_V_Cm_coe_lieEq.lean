-- Prove2me | Theorems.hex_a6.hex_1a.Thm_UpperTheory_V_Cm_coe_lieEq
-- name    : UpperTheory.V.Cm.coe_lieEq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T22:17:24.28528+00:00
-- url     : https://prove2.me/theorems/a61ac6b4-8fa7-510b-bcc9-0c1bd07c7ee4
-- title:
--   Cm: coe lie Eq
-- statement:
--   The Cm construction uses the coe lie Eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/ArchimedeanCompact/InfEmbGrpEq.lean#L49-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/ArchimedeanCompact/InfEmbGrpEq.lean#L49-L49

import Definitions.hex_f2.hex_d7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SiegelHeights_InfEmbGrpEq
import Definitions.hex_a9.hex_16.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ArchimedeanCompact_InfEmbGrpEq
import Theorems.hex_2e.hex_bc.Thm_UpperTheory_V_Fb_coe_lieEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] UpperTheory.V.Fb.coe_lieEq


set_option autoImplicit false
noncomputable section
open NumberField NumberField.mixedEmbedding Matrix GlobalTheory.CuspRep GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open UpperTheory UpperTheory.V UpperTheory.V.Cm
variable (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ)
variable {E a}

theorem UpperTheory.V.Cm.coe_lieEq (X : Lie E a) : (lieEq E a X : ArchMatrix E a) = matEq E a (Matrix.of X) := by sorry

attribute [defeq] UpperTheory.V.Cm.coe_lieEq
