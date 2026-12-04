-- Prove2me | Theorems.hex_9b.hex_8e.Thm_GroundTheory_ProfCoh_subsingleton_compactCohomologyRes_zero
-- name    : GroundTheory.ProfCoh.subsingleton_compactCohomologyRes_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T09:48:22.805989+00:00
-- url     : https://prove2.me/theorems/9b8e9c96-0aac-57a2-87e9-bede4b5616ea
-- title:
--   Prof Coh: subsingleton compact Cohomology Res zero
-- statement:
--   The Prof Coh construction uses the subsingleton compact Cohomology Res zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/BaseFormal.lean#L97-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/BaseFormal.lean#L97-L111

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
  {ι : Type u} {H : ι → Type u} [∀ v, Group (H v)] [∀ v, TopologicalSpace (H v)]
  [∀ v, IsTopologicalGroup (H v)] (φ : ∀ v, H v →ₜ* G)

theorem GroundTheory.ProfCoh.subsingleton_compactCohomologyRes_zero [Nonempty ι] (A : Rep.{u} k G) [IsDiscreteRep A] :
    Subsingleton (compactCohomologyRes φ A 0) := by sorry
