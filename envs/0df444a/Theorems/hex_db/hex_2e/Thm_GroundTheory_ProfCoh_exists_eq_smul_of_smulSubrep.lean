-- Prove2me | Theorems.hex_db.hex_2e.Thm_GroundTheory_ProfCoh_exists_eq_smul_of_smulSubrep
-- name    : GroundTheory.ProfCoh.exists_eq_smul_of_smulSubrep
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T09:42:43.505713+00:00
-- url     : https://prove2.me/theorems/db2e6b57-6a26-5019-afd4-c778db249344
-- title:
--   Prof Coh: exists eq smul of smul Subrep
-- statement:
--   The Prof Coh construction uses the exists eq smul of smul Subrep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoitouTate/Primary.lean#L82-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoitouTate/Primary.lean#L82-L84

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
variable {k G : Type u} [CommRing k] [Group G] (M : Rep.{u} k G) (c : k)

theorem GroundTheory.ProfCoh.exists_eq_smul_of_smulSubrep (x : smulSubrep M c) : ∃ m : M, x.1 = c • m := by sorry
