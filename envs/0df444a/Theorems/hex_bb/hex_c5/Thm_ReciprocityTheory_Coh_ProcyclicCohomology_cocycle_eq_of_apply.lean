-- Prove2me | Theorems.hex_bb.hex_c5.Thm_ReciprocityTheory_Coh_ProcyclicCohomology_cocycle_eq_of_apply
-- name    : ReciprocityTheory.Coh.ProcyclicCohomology.cocycle_eq_of_apply
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T17:43:44.680216+00:00
-- url     : https://prove2.me/theorems/bbc5921b-f12d-4cdf-a23c-fbd8f0d6561e
-- title:
--   Procyclic Cohomology: cocycle eq of apply
-- statement:
--   The Procyclic Cohomology construction uses the cocycle eq of apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/GroupCohomology/ModelComparisonDegreeZeroBijective.lean#L33-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/GroupCohomology/ModelComparisonDegreeZeroBijective.lean#L33-L63

import Definitions.hex_81.hex_8f.Def_ReciprocityTheory_GroupCohomology_MemZpowersQuot
import Definitions.hex_5b.hex_38.Def_ReciprocityTheory_GroupCohomology_FiniteLevel
import Definitions.hex_21.hex_b2.Def_ReciprocityTheory_GroupCohomology_ModelComparisonDegreeZeroBijective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.Coh
open ReciprocityTheory.Coh.ProcyclicCohomology
open ReciprocityTheory.Gal Topology
open scoped Pointwise
universe u
variable {R : Type u} [CommRing R] {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem ReciprocityTheory.Coh.ProcyclicCohomology.cocycle_eq_of_apply (M : TRep R G) [DiscreteTopology M.V] {s : G}
    (hs : Dense (Subgroup.zpowers s : Set G)) (c : G → M.V) (hc : c ∈ Z1 M.rho) (m : M.V)
    (hm : c s = M.rho s m - m) (g : G) : c g = M.rho g m - m := by sorry
