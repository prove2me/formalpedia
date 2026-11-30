-- Prove2me | Theorems.hex_53.hex_6b.Thm_GroundTheory_Automorphic_RightCosetSpace_mem_centralizerLattice
-- name    : GroundTheory.Automorphic.RightCosetSpace.mem_centralizerLattice
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:24:56.533872+00:00
-- url     : https://prove2.me/theorems/536b6400-f7c9-54a9-93f9-8c2b9a62ac18
-- title:
--   Right Coset Space: mem centralizer Lattice
-- statement:
--   The Right Coset Space construction uses the mem centralizer Lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TraceFormulaCentralizer.lean#L33-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TraceFormulaCentralizer.lean#L33-L35

import Mathlib
import Definitions.hex_5a.hex_8a.Def_GroundTheory_AutomorphicForms_TraceFormulaGeometric
import Definitions.hex_90.hex_a2.Def_GroundTheory_AutomorphicForms_TraceFormulaCentralizer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology Filter Set Function
open scoped ENNReal Pointwise
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.RightCosetSpace
variable {G : Type*} [Group G]

theorem GroundTheory.Automorphic.RightCosetSpace.mem_centralizerLattice {Γ : Subgroup G} {γ : G} {h : Subgroup.centralizer {γ}} :
    h ∈ centralizerLattice Γ γ ↔ (h : G) ∈ Γ := by sorry
