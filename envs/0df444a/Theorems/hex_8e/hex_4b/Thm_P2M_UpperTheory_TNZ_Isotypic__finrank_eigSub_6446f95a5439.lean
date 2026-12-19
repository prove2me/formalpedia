-- Prove2me | Theorems.hex_8e.hex_4b.Thm_P2M_UpperTheory_TNZ_Isotypic__finrank_eigSub_6446f95a5439
-- name    : P2M_UpperTheory_TNZ_Isotypic__finrank_eigSub_6446f95a5439
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T11:05:05.538033+00:00
-- url     : https://prove2.me/theorems/8e4b8823-1b60-5d3a-bbb7-46100c9419af
-- title:
--   P2 M Upper Theory TNZ Isotypic  finrank eig Sub 6446f95a5439: P2 M Upper Theory TNZ Isotypic  finrank eig Sub 6446f95a5439
-- statement:
--   The P2 M Upper Theory TNZ Isotypic  finrank eig Sub 6446f95a5439 construction uses the P2 M Upper Theory TNZ Isotypic  finrank eig Sub 6446f95a5439 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/Isotypic₂.lean#L94-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/Isotypic₂.lean#L94-L96

import Mathlib
import Definitions.hex_af.hex_44.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_ScalarOnInertiaProp
import Definitions.hex_80.hex_10.Def_P2M_Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_Isotypic__571165af50da387d
import Theorems.hex_e9.hex_b3.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FS_PLat_proj
import Theorems.hex_fd.hex_09.Thm_GlobalTheory_GalOfCusp_IsConjDual_trace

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

theorem P2M_UpperTheory_TNZ_Isotypic__finrank_eigSub_6446f95a5439 [FiniteDimensional ℂ V] (R : Γ →* Module.End ℂ V) (χ : Γ →* ℂˣ) :
    (finrank ℂ (eigSub R χ) : ℂ) = LinearMap.trace ℂ V (proj R χ) := by sorry

alias «UpperTheory».«TNZ».«Isotypic₂».«finrank_eigSub» := P2M_UpperTheory_TNZ_Isotypic__finrank_eigSub_6446f95a5439
