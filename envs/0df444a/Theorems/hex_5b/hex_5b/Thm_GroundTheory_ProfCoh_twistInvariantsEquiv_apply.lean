-- Prove2me | Theorems.hex_5b.hex_5b.Thm_GroundTheory_ProfCoh_twistInvariantsEquiv_apply
-- name    : GroundTheory.ProfCoh.twistInvariantsEquiv_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T11:05:24.715057+00:00
-- url     : https://prove2.me/theorems/5b5b5a7e-a863-5c44-bf73-aa4438ea09bc
-- title:
--   Prof Coh: twist Invariants Equiv apply
-- statement:
--   The Prof Coh construction uses the twist Invariants Equiv apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalEulerCharacteristic/CohomologyMapTensorRightMorCompCohomologyConj.lean#L185-L189
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalEulerCharacteristic/CohomologyMapTensorRightMorCompCohomologyConj.lean#L185-L189

import Mathlib
import Definitions.hex_f8.hex_db.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_TwistDefs
import Definitions.hex_11.hex_f9.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_CohomologyMapTensorRightMorCompCohomologyConj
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
open CategoryTheory MonoidalCategory
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (N : Subgroup G) (T M : Rep.{u} k G) [IsDiscreteRep T] [IsDiscreteRep M]
  (hM : ∀ (g : N) (m : M), M.ρ g m = m)
variable [N.Normal]
variable [CompactSpace N]

theorem GroundTheory.ProfCoh.twistInvariantsEquiv_apply [Module.Free k M] [Module.Finite k M] (n : ℕ)
    (z : ((cohomologyConjRep T N n).tprod (quotientRep N M hM)).invariants) :
    (twistInvariantsEquiv N T M hM n z : cohomology (Rep.res N.subtype (T ⊗ M)) n) =
      twistResEquiv N T M hM n z := by sorry
