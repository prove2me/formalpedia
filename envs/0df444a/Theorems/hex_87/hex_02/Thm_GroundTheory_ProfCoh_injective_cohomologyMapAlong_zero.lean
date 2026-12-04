-- Prove2me | Theorems.hex_87.hex_02.Thm_GroundTheory_ProfCoh_injective_cohomologyMapAlong_zero
-- name    : GroundTheory.ProfCoh.injective_cohomologyMapAlong_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T09:42:56.965748+00:00
-- url     : https://prove2.me/theorems/87026a58-b932-5e1d-8f69-785a57d7658e
-- title:
--   Prof Coh: injective cohomology Map Along zero
-- statement:
--   The Prof Coh construction uses the injective cohomology Map Along zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/BaseFormal.lean#L60-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/BaseFormal.lean#L60-L87

import Mathlib
import Definitions.hex_fd.hex_fb.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_Natural
import Definitions.hex_f2.hex_58.Def_GroundTheory_ProfiniteCohomology_CupProducts_Graded
import Definitions.hex_55.hex_7f.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Induced
import Definitions.hex_ec.hex_0f.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Torsion
import Definitions.hex_c6.hex_16.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_BaseFormal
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
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem GroundTheory.ProfCoh.injective_cohomologyMapAlong_zero {K : Type u} [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] (ψ : K →* G) (hψ : Continuous ψ) (A : Rep.{u} k G) [IsDiscreteRep A]
    [IsDiscreteRep (Rep.res ψ A)] :
    Function.Injective (cohomologyMapAlong ψ hψ (𝟙 (Rep.res ψ A)) 0).hom := by sorry
