-- Prove2me | Theorems.hex_b8.hex_a8.Thm_GroundTheory_ProfCoh_cohomologyCores_shapiroMap
-- name    : GroundTheory.ProfCoh.cohomologyCores_shapiroMap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T21:34:28.997487+00:00
-- url     : https://prove2.me/theorems/b8a81928-367b-5b4e-bb6b-5a38fb8d3b7a
-- title:
--   Prof Coh: cohomology Cores shapiro Map
-- statement:
--   The Prof Coh construction uses the cohomology Cores shapiro Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CupProducts/Projection.lean#L154-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CupProducts/Projection.lean#L154-L158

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

theorem GroundTheory.ProfCoh.cohomologyCores_shapiroMap (A : Rep.{u} k G) [IsDiscreteRep A]
    (w : cohomology (Rep.coind (U : Subgroup G).subtype (Rep.res (U : Subgroup G).subtype A)) p) :
    cohomologyCores U A p (shapiroMap U (Rep.res (U : Subgroup G).subtype A) p w) =
      cohomologyMap (coindTrace (U : Subgroup G) A) p w := by sorry
