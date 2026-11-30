-- Prove2me | Theorems.hex_4a.hex_f8.Thm_GroundTheory_ProfCoh_cochainsComplex_d_zero_apply
-- name    : GroundTheory.ProfCoh.cochainsComplex_d_zero_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T21:29:58.159767+00:00
-- url     : https://prove2.me/theorems/4af8548a-83cd-5444-b7bf-99f505a4d2d3
-- title:
--   Prof Coh: cochains Complex d zero apply
-- statement:
--   The Prof Coh construction uses the cochains Complex d zero apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/InflationRestriction/CohomologyResMemCohomologyConjInvariants.lean#L18-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/InflationRestriction/CohomologyResMemCohomologyConjInvariants.lean#L18-L26

import Mathlib
import Definitions.hex_b2.hex_87.Def_GroundTheory_TateCohomology_ConjAction
import Definitions.hex_8b.hex_20.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_DegreeOne
import Definitions.hex_13.hex_9f.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_CohomologyResMemCohomologyConjInvariants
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
open CategoryTheory groupCohomology
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (A : Rep.{u} k G) [IsDiscreteRep A]

theorem GroundTheory.ProfCoh.cochainsComplex_d_zero_apply (a : locallyConstantCochains A 0) (g : Fin 1 → G) :
    (((cochainsComplex A).d 0 1).hom a).1 g =
      A.ρ (g 0) (a.1 Fin.elim0) - a.1 Fin.elim0 := by sorry
