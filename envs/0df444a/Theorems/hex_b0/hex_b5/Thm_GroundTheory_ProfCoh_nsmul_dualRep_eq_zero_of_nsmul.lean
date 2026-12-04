-- Prove2me | Theorems.hex_b0.hex_b5.Thm_GroundTheory_ProfCoh_nsmul_dualRep_eq_zero_of_nsmul
-- name    : GroundTheory.ProfCoh.nsmul_dualRep_eq_zero_of_nsmul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T09:43:44.97358+00:00
-- url     : https://prove2.me/theorems/b0b5f619-7ec0-5944-b5ad-c705e51a6a28
-- title:
--   Prof Coh: nsmul dual Rep eq zero of nsmul
-- statement:
--   The Prof Coh construction uses the nsmul dual Rep eq zero of nsmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoitouTate/Primary.lean#L20-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoitouTate/Primary.lean#L20-L25

import Mathlib
import Definitions.hex_c3.hex_6c.Def_GroundTheory_ProfiniteCohomology_PoincarePairs
import Definitions.hex_fd.hex_36.Def_GroundTheory_ProfiniteCohomology_CohomologicalDimension_SubsingletonCohomologyOfPrimaryOfFinite
import Definitions.hex_b6.hex_48.Def_GroundTheory_ProfiniteCohomology_PoitouTate_Primary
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
variable {G : Type u} [Group G]

theorem GroundTheory.ProfCoh.nsmul_dualRep_eq_zero_of_nsmul {q : ℕ} {D M : Rep.{u} (ULift.{u} ℤ) G}
    (hM : ∀ m : M, q • m = 0) (f : dualRep D M) : q • f = 0 := by sorry
