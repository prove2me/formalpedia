-- Prove2me | Theorems.hex_90.hex_5b.Thm_P2M_UpperTheory_TNZ_Isotypic__card_ne_zero__fde57f1c4dfe
-- name    : P2M_UpperTheory_TNZ_Isotypic__card_ne_zero__fde57f1c4dfe
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T11:13:14.531857+00:00
-- url     : https://prove2.me/theorems/905b8d5c-6bf1-5ac1-ac7c-91ace4a295a2
-- title:
--   P2 M Upper Theory TNZ Isotypic  card ne zero  fde57f1c4dfe: P2 M Upper Theory TNZ Isotypic  card ne zero  fde57f1c4dfe
-- statement:
--   The P2 M Upper Theory TNZ Isotypic  card ne zero  fde57f1c4dfe construction uses the P2 M Upper Theory TNZ Isotypic  card ne zero  fde57f1c4dfe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/Isotypic₂.lean#L42-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/Isotypic₂.lean#L42-L44

import Mathlib
import Definitions.hex_af.hex_44.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_ScalarOnInertiaProp
import Definitions.hex_80.hex_10.Def_P2M_Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_Isotypic__571165af50da387d
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_d3.hex_6d.Thm_GlobalTheory_ThetaTrace_IsRepsModTors_card
import Theorems.hex_b7.hex_40.Thm_P2M_PI_SerBridgeGLW_card_ne_zero__dc2cceebfad7

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Polynomial Module
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.WeilDeligne GlobalTheory.LocLanglands
open UpperTheory UpperTheory.TNZ UpperTheory.TNZ.Isotypic₂
variable {Γ : Type*} [Group Γ] {V : Type*} [AddCommGroup V] [Module ℂ V]
variable [Fintype Γ]

theorem P2M_UpperTheory_TNZ_Isotypic__card_ne_zero__fde57f1c4dfe : (Fintype.card Γ : ℂ) ≠ 0 := by sorry

alias «UpperTheory».«TNZ».«Isotypic₂».«card_ne_zero'» := P2M_UpperTheory_TNZ_Isotypic__card_ne_zero__fde57f1c4dfe
