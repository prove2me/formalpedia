-- Prove2me | Theorems.hex_b1.hex_78.Thm_GroundTheory_ProfCoh_isTorsion_cohomology
-- name    : GroundTheory.ProfCoh.isTorsion_cohomology
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T05:34:07.306341+00:00
-- url     : https://prove2.me/theorems/b1789e44-fcb8-580a-abd9-a91774d0b413
-- title:
--   Prof Coh: is Torsion cohomology
-- statement:
--   The Prof Coh construction uses the is Torsion cohomology property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/Colimit.lean#L123-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/Colimit.lean#L123-L126

import Mathlib
import Definitions.hex_c1.hex_65.Def_GroundTheory_ProfiniteCohomology_ColimitDefs
import Definitions.hex_85.hex_b9.Def_GroundTheory_ProfiniteCohomology_FilteredHomology
import Definitions.hex_f9.hex_c9.Def_GroundTheory_ProfiniteCohomology_Factor
import Definitions.hex_ed.hex_d8.Def_GroundTheory_ProfiniteCohomology_DiscreteModules_IsDiscreteRepIffForallExistsOpenNormalSubgroup
import Definitions.hex_41.hex_97.Def_GroundTheory_TateCohomology_Annihilation
import Definitions.hex_af.hex_8d.Def_GroundTheory_ProfiniteCohomology_Colimit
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
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (A : Rep.{u} k G) [IsDiscreteRep A]
variable [CompactSpace G] [TotallyDisconnectedSpace G]

theorem GroundTheory.ProfCoh.isTorsion_cohomology {n : ℕ} (hn : 1 ≤ n) : IsAddTorsion (cohomology A n) := by sorry
