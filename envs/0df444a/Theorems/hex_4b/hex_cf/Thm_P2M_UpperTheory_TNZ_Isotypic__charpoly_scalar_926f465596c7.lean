-- Prove2me | Theorems.hex_4b.hex_cf.Thm_P2M_UpperTheory_TNZ_Isotypic__charpoly_scalar_926f465596c7
-- name    : P2M_UpperTheory_TNZ_Isotypic__charpoly_scalar_926f465596c7
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T11:20:41.419635+00:00
-- url     : https://prove2.me/theorems/4bcf0442-b1b0-5a5a-adae-81417ae25c28
-- title:
--   P2 M Upper Theory TNZ Isotypic  charpoly scalar 926f465596c7: P2 M Upper Theory TNZ Isotypic  charpoly scalar 926f465596c7
-- statement:
--   The P2 M Upper Theory TNZ Isotypic  charpoly scalar 926f465596c7 construction uses the P2 M Upper Theory TNZ Isotypic  charpoly scalar 926f465596c7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/Isotypic₂.lean#L168-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/Isotypic₂.lean#L168-L172

import Mathlib
import Definitions.hex_af.hex_44.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_ScalarOnInertiaProp
import Definitions.hex_80.hex_10.Def_P2M_Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_Isotypic__571165af50da387d
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C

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

theorem P2M_UpperTheory_TNZ_Isotypic__charpoly_scalar_926f465596c7 (f : Module.End ℂ W) (c : ℂ) (hf : ∀ v, f v = c • v) :
    f.charpoly = (X - C c) ^ finrank ℂ W := by sorry

alias «UpperTheory».«TNZ».«Isotypic₂».«charpoly_scalar» := P2M_UpperTheory_TNZ_Isotypic__charpoly_scalar_926f465596c7
