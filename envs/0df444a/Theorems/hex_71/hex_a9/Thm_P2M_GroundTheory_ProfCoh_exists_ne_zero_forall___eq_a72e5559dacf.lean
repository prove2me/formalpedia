-- Prove2me | Theorems.hex_71.hex_a9.Thm_P2M_GroundTheory_ProfCoh_exists_ne_zero_forall___eq_a72e5559dacf
-- name    : P2M_GroundTheory_ProfCoh_exists_ne_zero_forall___eq_a72e5559dacf
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T15:41:12.484164+00:00
-- url     : https://prove2.me/theorems/71a912d4-9928-562e-a74d-92dec10887f3
-- title:
--   P2 M Ground Theory Prof Coh exists ne zero forall   eq a72e5559dacf: P2 M Ground Theory Prof Coh exists ne zero forall   eq a72e5559dacf
-- statement:
--   The P2 M Ground Theory Prof Coh exists ne zero forall   eq a72e5559dacf construction uses the P2 M Ground Theory Prof Coh exists ne zero forall   eq a72e5559dacf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RealPlaces/VanishingIndex.lean#L20-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RealPlaces/VanishingIndex.lean#L20-L55

import Mathlib
import Definitions.hex_c4.hex_57.Def_GroundTheory_ProfiniteCohomology_RealPlaces_VanishingCriterion
import Definitions.hex_b1.hex_ca.Def_GroundTheory_ProfiniteCohomology_Shapiro
import Definitions.hex_fd.hex_36.Def_GroundTheory_ProfiniteCohomology_CohomologicalDimension_SubsingletonCohomologyOfPrimaryOfFinite
import Definitions.hex_b4.hex_b8.Def_GroundTheory_ProfiniteCohomology_CartierDual
import Definitions.hex_ef.hex_6c.Def_GroundTheory_ProfiniteCohomology_RealPlaces_VanishingIndex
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
open CategoryTheory Limits
universe u
attribute [local instance 2000] Rep.hV2
variable {W : Type u} [Group W]

theorem P2M_GroundTheory_ProfCoh_exists_ne_zero_forall___eq_a72e5559dacf (N : Rep.{u} (ULift.{u} ℤ) W) [Finite N] [Nontrivial N]
    (h2 : ∀ m : N, 2 • m = 0) (hN : ∀ w : W, ∃ k : ℕ, N.ρ (w ^ 2 ^ k) = 1) :
    ∃ m : N, m ≠ 0 ∧ ∀ w : W, N.ρ w m = m := by sorry

alias «GroundTheory».«ProfCoh».«exists_ne_zero_forall_ρ_eq» := P2M_GroundTheory_ProfCoh_exists_ne_zero_forall___eq_a72e5559dacf
