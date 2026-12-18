-- Prove2me | Theorems.hex_6d.hex_a9.Thm_P2M_UpperTheory_TNZ_Isotypic__mem_eigSub_78aa6a86ea9a
-- name    : P2M_UpperTheory_TNZ_Isotypic__mem_eigSub_78aa6a86ea9a
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T10:30:04.259323+00:00
-- url     : https://prove2.me/theorems/6da9500b-42bc-56bc-9b5c-656e5a35566d
-- title:
--   P2 M Upper Theory TNZ Isotypic  mem eig Sub 78aa6a86ea9a: P2 M Upper Theory TNZ Isotypic  mem eig Sub 78aa6a86ea9a
-- statement:
--   The P2 M Upper Theory TNZ Isotypic  mem eig Sub 78aa6a86ea9a construction uses the P2 M Upper Theory TNZ Isotypic  mem eig Sub 78aa6a86ea9a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/Isotypic₂.lean#L30-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/Isotypic₂.lean#L30-L31

import Mathlib
import Definitions.hex_af.hex_44.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_ScalarOnInertiaProp
import Definitions.hex_80.hex_10.Def_P2M_Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_Isotypic__571165af50da387d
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

theorem P2M_UpperTheory_TNZ_Isotypic__mem_eigSub_78aa6a86ea9a {R : Γ →* Module.End ℂ V} {χ : Γ →* ℂˣ} {v : V} :
    v ∈ eigSub R χ ↔ ∀ g, R g v = (χ g : ℂ) • v := by sorry

alias «UpperTheory».«TNZ».«Isotypic₂».«mem_eigSub» := P2M_UpperTheory_TNZ_Isotypic__mem_eigSub_78aa6a86ea9a
