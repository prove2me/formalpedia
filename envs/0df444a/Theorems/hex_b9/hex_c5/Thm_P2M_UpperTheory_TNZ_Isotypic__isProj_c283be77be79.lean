-- Prove2me | Theorems.hex_b9.hex_c5.Thm_P2M_UpperTheory_TNZ_Isotypic__isProj_c283be77be79
-- name    : P2M_UpperTheory_TNZ_Isotypic__isProj_c283be77be79
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T10:18:46.109758+00:00
-- url     : https://prove2.me/theorems/b9c50109-85bb-5983-bf9d-569fa6edba09
-- title:
--   P2 M Upper Theory TNZ Isotypic  is Proj c283be77be79: P2 M Upper Theory TNZ Isotypic  is Proj c283be77be79
-- statement:
--   The P2 M Upper Theory TNZ Isotypic  is Proj c283be77be79 construction uses the P2 M Upper Theory TNZ Isotypic  is Proj c283be77be79 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/Isotypic₂.lean#L91-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/Isotypic₂.lean#L91-L92

import Mathlib
import Definitions.hex_af.hex_44.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_ScalarOnInertiaProp
import Definitions.hex_80.hex_10.Def_P2M_Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_Isotypic__571165af50da387d
import Theorems.hex_e9.hex_b3.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FS_PLat_proj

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

theorem P2M_UpperTheory_TNZ_Isotypic__isProj_c283be77be79 (R : Γ →* Module.End ℂ V) (χ : Γ →* ℂˣ) : LinearMap.IsProj (eigSub R χ) (proj R χ) := by sorry

alias «UpperTheory».«TNZ».«Isotypic₂».«isProj» := P2M_UpperTheory_TNZ_Isotypic__isProj_c283be77be79
