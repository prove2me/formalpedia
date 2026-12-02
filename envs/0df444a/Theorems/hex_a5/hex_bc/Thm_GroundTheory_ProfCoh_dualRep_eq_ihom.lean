-- Prove2me | Theorems.hex_a5.hex_bc.Thm_GroundTheory_ProfCoh_dualRep_eq_ihom
-- name    : GroundTheory.ProfCoh.dualRep_eq_ihom
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T10:37:24.834875+00:00
-- url     : https://prove2.me/theorems/a5bca79e-21db-53c0-9283-82b6b91f7432
-- title:
--   Prof Coh: dual Rep eq ihom
-- statement:
--   The Prof Coh construction uses the dual Rep eq ihom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincareDuality/NsmulEqZeroOfNonemptyAddEquiv.lean#L24-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincareDuality/NsmulEqZeroOfNonemptyAddEquiv.lean#L24-L25

import Mathlib
import Definitions.hex_28.hex_70.Def_GroundTheory_ProfiniteCohomology_CupProducts_Pairing
import Definitions.hex_b4.hex_b8.Def_GroundTheory_ProfiniteCohomology_CartierDual
import Definitions.hex_70.hex_4f.Def_GroundTheory_ProfiniteCohomology_ClassFormations_CorestrictionDefs
import Definitions.hex_ca.hex_1e.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_NsmulEqZeroOfNonemptyAddEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory
universe u
attribute [local instance 2000] Rep.hV2
variable {k G : Type u} [CommRing k] [Group G]

theorem GroundTheory.ProfCoh.dualRep_eq_ihom (D M : Rep.{u} k G) : dualRep D M = (Rep.ihom M).obj D := by sorry
