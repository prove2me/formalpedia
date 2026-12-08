-- Prove2me | Theorems.hex_89.hex_2a.Thm_GlobalTheory_GLFinSmall_exists_compact_open_subgroup_subset
-- name    : GlobalTheory.GLFinSmall.exists_compact_open_subgroup_subset
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T02:15:37.561472+00:00
-- url     : https://prove2.me/theorems/892a9bd8-413a-56aa-b758-e869cfd95637
-- title:
--   GLFin Small: exists compact open subgroup subset
-- statement:
--   The GLFin Small construction uses the exists compact open subgroup subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCompactOpenSubgroupSubsetNhdsOne.lean#L38-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCompactOpenSubgroupSubsetNhdsOne.lean#L38-L57

import Mathlib
import Definitions.hex_19.hex_80.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemL2OfSmoothVector
import Definitions.hex_e9.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfMemWeakIn
import Definitions.hex_16.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompactClopenNhdsOneGLFiniteAdelesStatement
import Definitions.hex_10.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompactOpenSubgroupSubsetNhdsOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix GlobalTheory.AutomorphicL2Unitary GlobalTheory.OpTrace GlobalTheory.UnitaryBC GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.CuspQuot GlobalTheory.GLFin
open GlobalTheory GlobalTheory.GLFinSmall
open Set Filter Pointwise Topology

theorem GlobalTheory.GLFinSmall.exists_compact_open_subgroup_subset {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {W : Set G} (hWc : IsCompact W) (hWo : IsOpen W) (h1 : (1 : G) ∈ W) :
    ∃ U : Subgroup G, IsOpen (U : Set G) ∧ IsCompact (U : Set G) ∧ (U : Set G) ⊆ W := by sorry
