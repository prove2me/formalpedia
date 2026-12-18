-- Prove2me | Theorems.hex_75.hex_8a.Thm_P2M_UpperTheory_TNZ_Isotypic__proj_apply_of_mem_4cb2f7845e8e
-- name    : P2M_UpperTheory_TNZ_Isotypic__proj_apply_of_mem_4cb2f7845e8e
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T10:57:28.087863+00:00
-- url     : https://prove2.me/theorems/758a2824-9279-5d9a-9aa9-8bbf0501652e
-- title:
--   P2 M Upper Theory TNZ Isotypic  proj apply of mem 4cb2f7845e8e: P2 M Upper Theory TNZ Isotypic  proj apply of mem 4cb2f7845e8e
-- statement:
--   The P2 M Upper Theory TNZ Isotypic  proj apply of mem 4cb2f7845e8e construction uses the P2 M Upper Theory TNZ Isotypic  proj apply of mem 4cb2f7845e8e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/Isotypic₂.lean#L63-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/Isotypic₂.lean#L63-L68

import Mathlib
import Definitions.hex_af.hex_44.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_ScalarOnInertiaProp
import Definitions.hex_80.hex_10.Def_P2M_Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_Isotypic__571165af50da387d
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_e9.hex_b3.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FS_PLat_proj
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_d3.hex_6d.Thm_GlobalTheory_ThetaTrace_IsRepsModTors_card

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

theorem P2M_UpperTheory_TNZ_Isotypic__proj_apply_of_mem_4cb2f7845e8e (R : Γ →* Module.End ℂ V) (χ χ' : Γ →* ℂˣ) {v : V} (hv : v ∈ eigSub R χ') :
    proj R χ v = ((Fintype.card Γ : ℂ)⁻¹ * ∑ g, (((χ g)⁻¹ : ℂˣ) : ℂ) * (χ' g : ℂ)) • v := by sorry

alias «UpperTheory».«TNZ».«Isotypic₂».«proj_apply_of_mem» := P2M_UpperTheory_TNZ_Isotypic__proj_apply_of_mem_4cb2f7845e8e
