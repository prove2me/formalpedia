-- Prove2me | Theorems.hex_d0.hex_30.Thm_GroundTheory_ProfCoh_cohomologyMapAlong_conj
-- name    : GroundTheory.ProfCoh.cohomologyMapAlong_conj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T09:39:48.969939+00:00
-- url     : https://prove2.me/theorems/d030112f-7e8b-5cbf-86b5-b1d7265d3702
-- title:
--   Prof Coh: cohomology Map Along conj
-- statement:
--   The Prof Coh construction uses the cohomology Map Along conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/LocalMaps.lean#L119-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/LocalMaps.lean#L119-L149

import Mathlib
import Definitions.hex_7c.hex_b2.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_InnerConj
import Definitions.hex_d1.hex_6a.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_IsUnramifiedOutsideIffLeMaxUnramifiedOutside
import Definitions.hex_98.hex_87.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_LocalMaps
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
variable {k G H : Type u} [CommRing k] [Group G] [Group H] [TopologicalSpace G]
  [TopologicalSpace H] [IsTopologicalGroup G] [IsTopologicalGroup H] [CompactSpace G]

theorem GroundTheory.ProfCoh.cohomologyMapAlong_conj (A : Rep.{u} k G) [IsDiscreteRep A] {φ φ' : H →* G}
    (hφ : Continuous φ) (hφ' : Continuous φ') (g : G) (h : ∀ x, φ' x = g⁻¹ * φ x * g)
    [IsDiscreteRep (Rep.res φ A)] [IsDiscreteRep (Rep.res φ' A)] (n : ℕ) :
    cohomologyMapAlong φ' hφ' (𝟙 _) n =
      cohomologyMapAlong φ hφ (𝟙 _) n ≫
        cohomologyMapAlong (MonoidHom.id H) continuous_id (conjResMor A g h) n := by sorry
