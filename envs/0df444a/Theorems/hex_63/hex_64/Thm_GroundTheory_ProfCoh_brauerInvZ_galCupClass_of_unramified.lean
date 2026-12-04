-- Prove2me | Theorems.hex_63.hex_64.Thm_GroundTheory_ProfCoh_brauerInvZ_galCupClass_of_unramified
-- name    : GroundTheory.ProfCoh.brauerInvZ_galCupClass_of_unramified
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:56:43.079666+00:00
-- url     : https://prove2.me/theorems/6364ea5d-f13f-5578-8a9a-996112905d16
-- title:
--   Prof Coh: brauer Inv Z gal Cup Class of unramified
-- statement:
--   The Prof Coh construction uses the brauer Inv Z gal Cup Class of unramified property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalClassFormation/CupSymbolUnramified.lean#L196-L232
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalClassFormation/CupSymbolUnramified.lean#L196-L232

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
variable {F Ω : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [Field Ω] [Algebra F Ω] [IsSepClosure F Ω]
  [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω] [ValuativeExtension F Ω]

theorem GroundTheory.ProfCoh.brauerInvZ_galCupClass_of_unramified (ψ : Additive Gal(Ω/F) →ₜ+ QZ)
    (hψ : ∀ g ∈ (unramifiedDegree F Ω).ker, ψ (Additive.ofMul g) = 0) {σ : Gal(Ω/F)}
    (hσ : unramifiedDegree F Ω σ = Multiplicative.ofAdd 1) (x : Fˣ) :
    brauerInvZ F Ω (galCupClass F Ω ψ x) = ord (x : F) • ψ (Additive.ofMul σ) := by sorry
