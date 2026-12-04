-- Prove2me | Theorems.hex_ab.hex_cc.Thm_GroundTheory_ProfCoh_kummerTorsHom_eq_zero_iff
-- name    : GroundTheory.ProfCoh.kummerTorsHom_eq_zero_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:42:29.16596+00:00
-- url     : https://prove2.me/theorems/abccf53d-43fc-5fe2-934a-210a7a9cf542
-- title:
--   Prof Coh: kummer Tors Hom eq zero iff
-- statement:
--   The Prof Coh construction uses the kummer Tors Hom eq zero iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalEulerCharacteristic/KummerSeq.lean#L105-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalEulerCharacteristic/KummerSeq.lean#L105-L118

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

theorem GroundTheory.ProfCoh.kummerTorsHom_eq_zero_iff (i : ℕ) (x : cohomology (Rep.res N.subtype T) (i + 1)) :
    kummerTorsHom N hS (i + 1) x = 0 ↔ ∃ y, kummerModNHom N hS i y = x := by sorry
