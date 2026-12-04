-- Prove2me | Theorems.hex_99.hex_a3.Thm_GroundTheory_ProfCoh_charRestrict_apply
-- name    : GroundTheory.ProfCoh.charRestrict_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:56:19.881461+00:00
-- url     : https://prove2.me/theorems/99a3df2c-d41a-5810-aeb5-56eb6dcf6aa5
-- title:
--   Prof Coh: char Restrict apply
-- statement:
--   The Prof Coh construction uses the char Restrict apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalClassFormation/CupSymbolUnramified.lean#L81-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalClassFormation/CupSymbolUnramified.lean#L81-L94

import Mathlib
import Definitions.hex_29.hex_e6.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_CupSymbolDefs
import Definitions.hex_e0.hex_da.Def_GroundTheory_ProfiniteCohomology_CyclicCupBrauer
import Definitions.hex_2d.hex_14.Def_GroundTheory_ProfiniteCohomology_CyclicCup
import Definitions.hex_25.hex_56.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_ExistsEqNsmulOfProjEqZero
import Definitions.hex_2d.hex_df.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_CupSymbolUnramified
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory IntermediateField GroundTheory.LocalField ValuativeRel groupCohomology
open GroundTheory.LocalField.Abstract GroundTheory.LocalField.Abstract.ProfiniteInteger
attribute [local instance 2000] Rep.hV2 Submodule.module Submodule.Quotient.module
variable {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] [IsGalois F Ω]

theorem GroundTheory.ProfCoh.charRestrict_apply (E : IntermediateField F Ω) [Normal F E]
    (ψ : Additive Gal(Ω/F) →ₜ+ QZ) (hE : ∀ g ∈ E.fixingSubgroup, ψ (Additive.ofMul g) = 0)
    (g : Gal(Ω/F)) :
    charRestrict E ψ hE (Additive.ofMul (AlgEquiv.restrictNormalHom E g)) = charAdd ψ (Additive.ofMul g) := by sorry
