-- Prove2me | Theorems.hex_5d.hex_3c.Thm_GroundTheory_ProfCoh_cochainOf_cochainsMap_f
-- name    : GroundTheory.ProfCoh.cochainOf_cochainsMap_f
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T09:38:04.95615+00:00
-- url     : https://prove2.me/theorems/5d3ccfc6-ee28-5516-b993-c351a2970b84
-- title:
--   Prof Coh: cochain Of cochains Map f
-- statement:
--   The Prof Coh construction uses the cochain Of cochains Map f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CupProducts/ExistsCocycleMapFEqD.lean#L21-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CupProducts/ExistsCocycleMapFEqD.lean#L21-L23

import Mathlib
import Definitions.hex_04.hex_1f.Def_GroundTheory_ProfiniteCohomology_CupProducts
import Definitions.hex_00.hex_79.Def_GroundTheory_ProfiniteCohomology_CupProducts_Cocycles
import Definitions.hex_01.hex_80.Def_GroundTheory_ProfiniteCohomology_ContinuousCochains_LongExactSequence
import Definitions.hex_ca.hex_ec.Def_GroundTheory_ProfiniteCohomology_CupProducts_ExistsCocycleMapFEqD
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
variable {A B : Rep.{u} k G} [IsDiscreteRep A] [IsDiscreteRep B]

theorem GroundTheory.ProfCoh.cochainOf_cochainsMap_f (f : A ⟶ B) {i : ℕ} (a : (cochainsComplex A).X i) :
    cochainOf B ((cochainsMap f).f i a) = fun σ => f.hom (cochainOf A a σ) := by sorry
