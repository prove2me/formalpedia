-- Prove2me | Theorems.hex_b2.hex_ce.Thm_GroundTheory_ProfCoh_coindCosetElt_out_inv
-- name    : GroundTheory.ProfCoh.coindCosetElt_out_inv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T13:53:52.329753+00:00
-- url     : https://prove2.me/theorems/b2ceeec6-2efc-5144-af10-bf964c64e071
-- title:
--   Prof Coh: coind Coset Elt out inv
-- statement:
--   The Prof Coh construction uses the coind Coset Elt out inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalEulerCharacteristic/ShapiroCoind.lean#L167-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalEulerCharacteristic/ShapiroCoind.lean#L167-L170

import Mathlib
import Definitions.hex_f3.hex_78.Def_GroundTheory_ProfiniteCohomology_GlobalEulerCharacteristic_ShapiroDefs
import Definitions.hex_dc.hex_b2.Def_GroundTheory_ProfiniteCohomology_EulerCharDefs
import Definitions.hex_96.hex_ef.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_BaseChangeModules
import Definitions.hex_65.hex_47.Def_GroundTheory_ProfiniteCohomology_GlobalEulerCharacteristic_ShapiroCoind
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
open CategoryTheory
universe u
noncomputable section
variable {k G : Type u} [CommRing k] [Group G] (U : Subgroup G) (B : Rep.{u} k U)

theorem GroundTheory.ProfCoh.coindCosetElt_out_inv (c : G ⧸ U) : coindCosetElt U c.out⁻¹ = 1 := by sorry
