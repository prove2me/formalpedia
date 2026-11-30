-- Prove2me | Theorems.hex_ad.hex_71.Thm_GroundTheory_ProfCoh_cohomologyCores_cup_cohomologyRes
-- name    : GroundTheory.ProfCoh.cohomologyCores_cup_cohomologyRes
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T21:34:28.985904+00:00
-- url     : https://prove2.me/theorems/ad7183ff-9449-515f-9efa-b0a2325f77c9
-- title:
--   Prof Coh: cohomology Cores cup cohomology Res
-- statement:
--   The Prof Coh construction uses the cohomology Cores cup cohomology Res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CupProducts/Projection.lean#L160-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CupProducts/Projection.lean#L160-L175

import Mathlib
import Definitions.hex_de.hex_e1.Def_GroundTheory_ProfiniteCohomology_CupProducts_Functoriality
import Definitions.hex_b1.hex_ca.Def_GroundTheory_ProfiniteCohomology_Shapiro
import Definitions.hex_28.hex_a0.Def_GroundTheory_ProfiniteCohomology_CupProducts_Projection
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
open CategoryTheory MonoidalCategory TensorProduct
universe u
variable {k G : Type u} [CommRing k] [Group G]
variable [TopologicalSpace G] [IsTopologicalGroup G]
variable [CompactSpace G] (U : OpenSubgroup G) {A B : Rep.{u} k G} [IsDiscreteRep A]
  [IsDiscreteRep B] {p q n : ℕ}

theorem GroundTheory.ProfCoh.cohomologyCores_cup_cohomologyRes (h : p + q = n)
    (x : cohomology (Rep.res (U : Subgroup G).subtype A) p) (y : cohomology B q) :
    cohomologyCores U (A ⊗ B) n (cohomologyMap (resTensorIso (U : Subgroup G).subtype A B).inv n
        (cup h x (cohomologyRes B U q y))) =
      cup h (cohomologyCores U A p x) y := by sorry
