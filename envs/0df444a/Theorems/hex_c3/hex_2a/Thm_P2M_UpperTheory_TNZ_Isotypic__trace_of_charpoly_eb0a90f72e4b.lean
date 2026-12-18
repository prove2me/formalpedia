-- Prove2me | Theorems.hex_c3.hex_2a.Thm_P2M_UpperTheory_TNZ_Isotypic__trace_of_charpoly_eb0a90f72e4b
-- name    : P2M_UpperTheory_TNZ_Isotypic__trace_of_charpoly_eb0a90f72e4b
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T10:52:58.328354+00:00
-- url     : https://prove2.me/theorems/c32a508d-0ae6-55f0-98c2-b8a44e20e5c2
-- title:
--   P2 M Upper Theory TNZ Isotypic  trace of charpoly eb0a90f72e4b: P2 M Upper Theory TNZ Isotypic  trace of charpoly eb0a90f72e4b
-- statement:
--   The P2 M Upper Theory TNZ Isotypic  trace of charpoly eb0a90f72e4b construction uses the P2 M Upper Theory TNZ Isotypic  trace of charpoly eb0a90f72e4b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/Isotypic₂.lean#L162-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/Isotypic₂.lean#L162-L166

import Mathlib
import Definitions.hex_af.hex_44.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_ScalarOnInertiaProp
import Definitions.hex_80.hex_10.Def_P2M_Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_Isotypic__571165af50da387d
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C
import Theorems.hex_fd.hex_09.Thm_GlobalTheory_GalOfCusp_IsConjDual_trace
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
variable {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

theorem P2M_UpperTheory_TNZ_Isotypic__trace_of_charpoly_eb0a90f72e4b {m : ℕ} (f : Module.End ℂ W) (c : Fin m → ℂ) (d : Fin m → ℕ)
    (hf : f.charpoly = ∏ b, (X - C (c b)) ^ d b) : LinearMap.trace ℂ W f = ∑ b, (d b : ℂ) * c b := by sorry

alias «UpperTheory».«TNZ».«Isotypic₂».«trace_of_charpoly» := P2M_UpperTheory_TNZ_Isotypic__trace_of_charpoly_eb0a90f72e4b
