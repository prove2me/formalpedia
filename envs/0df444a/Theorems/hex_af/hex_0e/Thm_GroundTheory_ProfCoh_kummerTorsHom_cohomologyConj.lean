-- Prove2me | Theorems.hex_af.hex_0e.Thm_GroundTheory_ProfCoh_kummerTorsHom_cohomologyConj
-- name    : GroundTheory.ProfCoh.kummerTorsHom_cohomologyConj
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T21:37:05.762487+00:00
-- url     : https://prove2.me/theorems/af0e1691-49dd-5f42-95e5-49947e2c27ec
-- title:
--   Prof Coh: kummer Tors Hom cohomology Conj
-- statement:
--   The Prof Coh construction uses the kummer Tors Hom cohomology Conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalEulerCharacteristic/KummerSeq.lean#L139-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalEulerCharacteristic/KummerSeq.lean#L139-L143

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
variable [N.Normal]

theorem GroundTheory.ProfCoh.kummerTorsHom_cohomologyConj (i : ℕ) (g : G) (x : cohomology (Rep.res N.subtype T) i) :
    ((kummerTorsHom N hS i ((cohomologyConj T N i g).hom x) : TorsN _ n) :
        cohomology (Rep.res N.subtype O) i) =
      (cohomologyConj O N i g).hom (kummerTorsHom N hS i x) := by sorry
