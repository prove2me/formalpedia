-- Prove2me | Theorems.hex_a7.hex_ac.Thm_GroundTheory_ProfCoh_h2IntAddEquiv_charClass
-- name    : GroundTheory.ProfCoh.h2IntAddEquiv_charClass
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:56:42.518639+00:00
-- url     : https://prove2.me/theorems/a7ac170b-5f9a-5b46-8c6e-e4da187aab6c
-- title:
--   Prof Coh: h2 Int Add Equiv char Class
-- statement:
--   The Prof Coh construction uses the h2 Int Add Equiv char Class property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalClassFormation/CupSymbolUnramified.lean#L19-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalClassFormation/CupSymbolUnramified.lean#L19-L21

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
variable {G : Type} [Group G] [Fintype G]

theorem GroundTheory.ProfCoh.h2IntAddEquiv_charClass (χ : Additive G →+ AddCircle (1 : ℚ)) :
    GroundTheory.GroupCoh.h2IntAddEquiv G (charClass χ) = χ := by sorry
