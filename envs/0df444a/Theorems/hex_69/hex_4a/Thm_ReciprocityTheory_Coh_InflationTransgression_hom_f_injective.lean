-- Prove2me | Theorems.hex_69.hex_4a.Thm_ReciprocityTheory_Coh_InflationTransgression_hom_f_injective
-- name    : ReciprocityTheory.Coh.InflationTransgression.hom_f_injective
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T17:42:39.299865+00:00
-- url     : https://prove2.me/theorems/694a72d6-c2fb-4bf1-a3e9-81d14e30727d
-- title:
--   Inflation Transgression: hom f injective
-- statement:
--   The Inflation Transgression construction uses the hom f injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/GroupCohomology/TransgressionB.lean#L64-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/GroupCohomology/TransgressionB.lean#L64-L72

import Definitions.hex_51.hex_c2.Def_ReciprocityTheory_GroupCohomology_CupConnRightStatement
import Definitions.hex_52.hex_e7.Def_ReciprocityTheory_GroupCohomology_DEqZeroOfMemB
import Definitions.hex_9a.hex_58.Def_ReciprocityTheory_GroupCohomology_InfRes
import Definitions.hex_06.hex_68.Def_ReciprocityTheory_GroupCohomology_TransgressionA
import Definitions.hex_05.hex_e3.Def_ReciprocityTheory_GroupCohomology_TransgressionB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.Coh ReciprocityTheory.Coh.InflationTransgression
open ReciprocityTheory.Gal ReciprocityTheory.Coh Cx Function InflationRestrictionInvariants
universe u
noncomputable section
variable {R : Type u} [CommRing R] {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (M : TRep R G) (N : Subgroup G) [N.Normal] (Q : TRep R (G ⧸ N)) (P : Pair Q M)
  (hP : IsInvRep M N Q P)
include hP

theorem ReciprocityTheory.Coh.InflationTransgression.hom_f_injective (n : ℕ) : Injective (P.hom.f n) := by sorry
