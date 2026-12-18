-- Prove2me | Theorems.hex_77.hex_97.Thm_P2M_UpperTheory_TNZ_Isotypic__proj_mem_9ecdca249e3e
-- name    : P2M_UpperTheory_TNZ_Isotypic__proj_mem_9ecdca249e3e
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T10:31:02.685543+00:00
-- url     : https://prove2.me/theorems/779773db-f5e8-5a2e-af29-5ab584fa8cc5
-- title:
--   P2 M Upper Theory TNZ Isotypic  proj mem 9ecdca249e3e: P2 M Upper Theory TNZ Isotypic  proj mem 9ecdca249e3e
-- statement:
--   The P2 M Upper Theory TNZ Isotypic  proj mem 9ecdca249e3e construction uses the P2 M Upper Theory TNZ Isotypic  proj mem 9ecdca249e3e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/Isotypic₂.lean#L78-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/Isotypic₂.lean#L78-L89

import Mathlib
import Definitions.hex_af.hex_44.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_ScalarOnInertiaProp
import Definitions.hex_80.hex_10.Def_P2M_Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_Isotypic__571165af50da387d
import Theorems.hex_26.hex_0e.Thm_Formalism_HermitianLattices_Ext_L3_U0_proj_mem
import Theorems.hex_9f.hex_73.Thm_Formalism_IndefR_Cx_proj_mem
import Theorems.hex_e9.hex_b3.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FS_PLat_proj
import Theorems.hex_2a.hex_54.Thm_GlobalTheory_ZH_GradedCharts_proj_mem
import Theorems.hex_96.hex_45.Thm_PI_ScRefExists_WF_proj_mem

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

theorem P2M_UpperTheory_TNZ_Isotypic__proj_mem_9ecdca249e3e (R : Γ →* Module.End ℂ V) (χ : Γ →* ℂˣ) (v : V) : proj R χ v ∈ eigSub R χ := by sorry

alias «UpperTheory».«TNZ».«Isotypic₂».«proj_mem» := P2M_UpperTheory_TNZ_Isotypic__proj_mem_9ecdca249e3e
