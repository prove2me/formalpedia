-- Prove2me | Theorems.hex_b2.hex_77.Thm_GroundTheory_ProfCoh_H0Iso_hom_cohomology_class_zero
-- name    : GroundTheory.ProfCoh.H0Iso_hom_cohomology_class_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T05:38:50.482487+00:00
-- url     : https://prove2.me/theorems/b277d5c4-12ec-57b9-b2c3-fdc7957d8361
-- title:
--   Prof Coh: H0 Iso hom cohomology class zero
-- statement:
--   The Prof Coh construction uses the H0 Iso hom cohomology class zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalEulerCharacteristic/H0IsoHomCohomologyClassZero.lean#L17-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalEulerCharacteristic/H0IsoHomCohomologyClassZero.lean#L17-L27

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

theorem GroundTheory.ProfCoh.H0Iso_hom_cohomology_class_zero (A : Rep.{u} k G) [IsDiscreteRep A] (z : cocycles A 0) :
    (((H0Iso A).hom.hom (cohomologyπ A 0 z) : A.ρ.invariants) : A) =
      cochainOf A (cocycleι A 0 z) Fin.elim0 := by sorry
