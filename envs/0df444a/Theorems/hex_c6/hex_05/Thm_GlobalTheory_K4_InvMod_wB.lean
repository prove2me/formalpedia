-- Prove2me | Theorems.hex_c6.hex_05.Thm_GlobalTheory_K4_InvMod_wB
-- name    : GlobalTheory.K4.InvMod.wB
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T17:14:14.245617+00:00
-- url     : https://prove2.me/theorems/c605a72d-2977-5e1f-986a-3a0980ee450c
-- title:
--   Inv Mod: w B
-- statement:
--   The Inv Mod construction uses the w B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ActWBOfInvariant.lean#L200-L208
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ActWBOfInvariant.lean#L200-L208

import Mathlib
import Definitions.hex_85.hex_51.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CycMOfNot
import Definitions.hex_b2.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsScalarTowerMdlOm
import Definitions.hex_ce.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Foundations_LiftSLMapMulInvMem
import Definitions.hex_68.hex_56.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SlMulToRingEquiv
import Definitions.hex_a1.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ActWBOfInvariant
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups Matrix
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV
open GlobalTheory GlobalTheory.K4
open GlobalTheory.KZ GlobalTheory.Ord2
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}

theorem GlobalTheory.K4.InvMod.wB {X : Tower Ω ε} {l N : ℕ} [Fact l.Prime] [NeZero N] (h : Nat.Coprime l N) {n : ℕ} {b : X.Fn l}
    (hb : InvMod X l n (Gam N l) b) : InvMod X l n (Gam N l) (wB X l N b) := by sorry
