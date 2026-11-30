-- Prove2me | Theorems.hex_7e.hex_dd.Thm_GroundTheory_ProfCoh_cohomologyMap_cohomologyMapAlong
-- name    : GroundTheory.ProfCoh.cohomologyMap_cohomologyMapAlong
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T21:34:30.668722+00:00
-- url     : https://prove2.me/theorems/7edded1e-d239-593c-8e73-5acba5d4b581
-- title:
--   Prof Coh: cohomology Map cohomology Map Along
-- statement:
--   The Prof Coh construction uses the cohomology Map cohomology Map Along property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CupProducts/Projection.lean#L122-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CupProducts/Projection.lean#L122-L132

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
variable {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (φ : H →* G)
  (hφ : Continuous φ) {p : ℕ}

theorem GroundTheory.ProfCoh.cohomologyMap_cohomologyMapAlong {A : Rep.{u} k G} {B B' : Rep.{u} k H} [IsDiscreteRep A]
    [IsDiscreteRep B] [IsDiscreteRep B'] (f : Rep.res φ A ⟶ B) (g : B ⟶ B')
    (w : cohomology A p) :
    cohomologyMap g p (cohomologyMapAlong φ hφ f p w) = cohomologyMapAlong φ hφ (f ≫ g) p w := by sorry
