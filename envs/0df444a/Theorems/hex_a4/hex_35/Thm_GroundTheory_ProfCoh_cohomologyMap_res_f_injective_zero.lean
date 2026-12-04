-- Prove2me | Theorems.hex_a4.hex_35.Thm_GroundTheory_ProfCoh_cohomologyMap_res_f_injective_zero
-- name    : GroundTheory.ProfCoh.cohomologyMap_res_f_injective_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T09:43:14.766629+00:00
-- url     : https://prove2.me/theorems/a43542db-010c-56ef-972f-6a418a641594
-- title:
--   Prof Coh: cohomology Map res f injective zero
-- statement:
--   The Prof Coh construction uses the cohomology Map res f injective zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalEulerCharacteristic/KummerSeq.lean#L122-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalEulerCharacteristic/KummerSeq.lean#L122-L131

import Mathlib
import Definitions.hex_7a.hex_b7.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_H0IsoHomCohomologyClassZero
import Definitions.hex_66.hex_79.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_AdditiveSnake
import Definitions.hex_14.hex_95.Def_GroundTheory_ProfiniteCohomology_GlobalEulerCharacteristic_KummerSeq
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
noncomputable section
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (N : Subgroup G) {T O : Rep.{u} (ULift.{u} ℤ) G} [IsDiscreteRep T] [IsDiscreteRep O]
  {n : ℕ} {f : T ⟶ O} {w : f ≫ (n • 𝟙 O) = 0} (hS : (ShortComplex.mk f (n • 𝟙 O) w).ShortExact)
include hS

theorem GroundTheory.ProfCoh.cohomologyMap_res_f_injective_zero :
    Function.Injective (cohomologyMap ((Rep.resFunctor N.subtype).map f) 0).hom := by sorry
