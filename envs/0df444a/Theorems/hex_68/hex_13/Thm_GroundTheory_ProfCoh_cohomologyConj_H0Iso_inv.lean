-- Prove2me | Theorems.hex_68.hex_13.Thm_GroundTheory_ProfCoh_cohomologyConj_H0Iso_inv
-- name    : GroundTheory.ProfCoh.cohomologyConj_H0Iso_inv
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T05:41:02.810874+00:00
-- url     : https://prove2.me/theorems/6813fd71-9681-5617-96ff-646a6234db7a
-- title:
--   Prof Coh: cohomology Conj H0 Iso inv
-- statement:
--   The Prof Coh construction uses the cohomology Conj H0 Iso inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalEulerCharacteristic/H0IsoHomCohomologyClassZero.lean#L71-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalEulerCharacteristic/H0IsoHomCohomologyClassZero.lean#L71-L76

import Mathlib
import Definitions.hex_00.hex_dc.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_ConjAction
import Definitions.hex_cf.hex_a7.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_Kummer
import Definitions.hex_00.hex_79.Def_GroundTheory_ProfiniteCohomology_CupProducts_Cocycles
import Definitions.hex_7a.hex_b7.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_H0IsoHomCohomologyClassZero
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
open CategoryTheory groupCohomology
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (A : Rep.{u} k G) [IsDiscreteRep A] (N : Subgroup G) [N.Normal]

theorem GroundTheory.ProfCoh.cohomologyConj_H0Iso_inv (g : G) (a : (Rep.res N.subtype A).ρ.invariants) :
    (cohomologyConj A N 0 g).hom ((H0Iso (Rep.res N.subtype A)).inv.hom a) =
      (H0Iso (Rep.res N.subtype A)).inv.hom (invariantsConj A N g a) := by sorry
