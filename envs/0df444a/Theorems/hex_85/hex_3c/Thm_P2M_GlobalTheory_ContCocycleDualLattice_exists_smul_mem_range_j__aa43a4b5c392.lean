-- Prove2me | Theorems.hex_85.hex_3c.Thm_P2M_GlobalTheory_ContCocycleDualLattice_exists_smul_mem_range_j__aa43a4b5c392
-- name    : P2M_GlobalTheory_ContCocycleDualLattice_exists_smul_mem_range_j__aa43a4b5c392
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:31:54.136073+00:00
-- url     : https://prove2.me/theorems/853cfecd-af20-4c56-9ac2-448224df42b7
-- title:
--   P2 M Global Theory Cont Cocycle Dual Lattice exists smul mem range j  aa43a4b5c392: P2 M Global Theory Cont Cocycle Dual Lattice exists smul mem range j  aa43a4b5c392
-- statement:
--   The P2 M Global Theory Cont Cocycle Dual Lattice exists smul mem range j  aa43a4b5c392 construction uses the P2 M Global Theory Cont Cocycle Dual Lattice exists smul mem range j  aa43a4b5c392 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SpanOfLocalCohomologyShape.lean#L72-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SpanOfLocalCohomologyShape.lean#L72-L85

import Mathlib
import Definitions.hex_09.hex_e1.Def_Formalism_WachLatticeTwists_LatticeDualFibres_FibreDualStable
import Definitions.hex_11.hex_81.Def_Formalism_GaloisCohomology_StatementLoc
import Definitions.hex_ed.hex_ca.Def_ReciprocityTheory_ReductiveGroups_TraceFormulas_LatDefs
import Definitions.hex_46.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanOfLocalCohomologyShape
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.Gal Formalism.RepresentationBoundsCohomology.LOC
open GlobalTheory GlobalTheory.ContCocycleDualLattice
universe u
variable {O G VT VT' : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [TopologicalSpace O] [TopologicalSpace (FractionRing O)]
    [IsTopologicalAddGroup (FractionRing O)] [ContinuousSMul O (FractionRing O)]
    [Group G] [TopologicalSpace G]
    [AddCommGroup VT] [Module O VT] [TopologicalSpace VT] [IsTopologicalAddGroup VT]
    [ContinuousSMul O VT]
    [AddCommGroup VT'] [Module O VT'] [TopologicalSpace VT'] [IsTopologicalAddGroup VT']
    [ContinuousSMul O VT'] (D : LatData O G VT VT')

theorem P2M_GlobalTheory_ContCocycleDualLattice_exists_smul_mem_range_j__aa43a4b5c392 [CompactSpace G]
    (hO : IsOpen (Set.range (algebraMap O (FractionRing O)))) (hT : D.T.FG) (y : H1 D.ρT') :
    ∃ c : O, c ≠ 0 ∧ c • y ∈ LinearMap.range D.j' := by sorry

alias «GlobalTheory».«ContCocycleDualLattice».«exists_smul_mem_range_j'» := P2M_GlobalTheory_ContCocycleDualLattice_exists_smul_mem_range_j__aa43a4b5c392
