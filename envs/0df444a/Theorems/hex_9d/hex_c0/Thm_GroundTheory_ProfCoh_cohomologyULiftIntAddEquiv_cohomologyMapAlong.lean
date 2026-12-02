-- Prove2me | Theorems.hex_9d.hex_c0.Thm_GroundTheory_ProfCoh_cohomologyULiftIntAddEquiv_cohomologyMapAlong
-- name    : GroundTheory.ProfCoh.cohomologyULiftIntAddEquiv_cohomologyMapAlong
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T09:38:53.257177+00:00
-- url     : https://prove2.me/theorems/9dc05f6e-af2c-5e7c-9e72-167623793898
-- title:
--   Prof Coh: cohomology ULift Int Add Equiv cohomology Map Along
-- statement:
--   The Prof Coh construction uses the cohomology ULift Int Add Equiv cohomology Map Along property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalClassFormation/CupSymbolBridge.lean#L172-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalClassFormation/CupSymbolBridge.lean#L172-L186

import Mathlib
import Definitions.hex_04.hex_1f.Def_GroundTheory_ProfiniteCohomology_CupProducts
import Definitions.hex_00.hex_79.Def_GroundTheory_ProfiniteCohomology_CupProducts_Cocycles
import Definitions.hex_3c.hex_0f.Def_GroundTheory_ProfiniteCohomology_CohomologyFunctoriality
import Definitions.hex_f0.hex_1a.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_FiniteVanishing_IntScalars
import Definitions.hex_f5.hex_fd.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_CupSymbolBridge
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
open CategoryTheory Limits groupCohomology
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (A : Rep.{0} (ULift.{0} ℤ) G) [IsDiscreteRep A]

theorem GroundTheory.ProfCoh.cohomologyULiftIntAddEquiv_cohomologyMapAlong {H : Type} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] {B : Rep.{0} (ULift.{0} ℤ) H} [IsDiscreteRep B] (φ : H →* G)
    (hφ : Continuous φ) (f : Rep.res φ A ⟶ B)
    (f' : Rep.res φ (uliftIntToIntRep A) ⟶ uliftIntToIntRep B) (hf : ∀ a, f'.hom a = f.hom a)
    (n : ℕ) (x : cohomology A n) :
    cohomologyULiftIntAddEquiv B n (cohomologyMapAlong φ hφ f n x) =
      cohomologyMapAlong φ hφ f' n (cohomologyULiftIntAddEquiv A n x) := by sorry
