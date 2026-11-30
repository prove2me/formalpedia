-- Prove2me | Theorems.hex_b9.hex_c9.Thm_P2M_GroundTheory_ProfCoh_cochainOf_cocycle__unitCocycle_db435cfbb943
-- name    : P2M_GroundTheory_ProfCoh_cochainOf_cocycle__unitCocycle_db435cfbb943
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T21:32:09.783999+00:00
-- url     : https://prove2.me/theorems/b9c99d99-48aa-4a5d-8d08-3e774126e9e8
-- title:
--   P2 M Ground Theory Prof Coh cochain Of cocycle  unit Cocycle db435cfbb943: P2 M Ground Theory Prof Coh cochain Of cocycle  unit Cocycle db435cfbb943
-- statement:
--   The P2 M Ground Theory Prof Coh cochain Of cocycle  unit Cocycle db435cfbb943 construction uses the P2 M Ground Theory Prof Coh cochain Of cocycle  unit Cocycle db435cfbb943 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CupProducts/CohomologyMapRightUnitorCupUnitClass.lean#L39-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CupProducts/CohomologyMapRightUnitorCupUnitClass.lean#L39-L41

import Mathlib
import Definitions.hex_04.hex_1f.Def_GroundTheory_ProfiniteCohomology_CupProducts
import Definitions.hex_00.hex_79.Def_GroundTheory_ProfiniteCohomology_CupProducts_Cocycles
import Definitions.hex_fa.hex_00.Def_GroundTheory_ProfiniteCohomology_CupProducts_CohomologyMapRightUnitorCupUnitClass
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
open CategoryTheory MonoidalCategory groupCohomology GroundTheory.GroupCoh
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem P2M_GroundTheory_ProfCoh_cochainOf_cocycle__unitCocycle_db435cfbb943 :
    cochainOf _ (cocycleι _ 0 (unitCocycle (k := k) (G := G))) = oneCochain := by sorry

alias «GroundTheory».«ProfCoh».«cochainOf_cocycleι_unitCocycle» := P2M_GroundTheory_ProfCoh_cochainOf_cocycle__unitCocycle_db435cfbb943
