-- Prove2me | Theorems.hex_83.hex_d1.Thm_GroundTheory_Automorphic_RightCosetSpace_isFundamentalDomain_centralizerLattice
-- name    : GroundTheory.Automorphic.RightCosetSpace.isFundamentalDomain_centralizerLattice
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:18:57.377915+00:00
-- url     : https://prove2.me/theorems/83d1662a-7af8-5bae-b0d9-d8a672d8247c
-- title:
--   Right Coset Space: is Fundamental Domain centralizer Lattice
-- statement:
--   The Right Coset Space construction uses the is Fundamental Domain centralizer Lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TraceFormulaCentralizer.lean#L153-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TraceFormulaCentralizer.lean#L153-L174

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
variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [BorelSpace G] (Γ : Subgroup G) [DiscreteTopology Γ]
omit [LocallyCompactSpace G] [T2Space G]

theorem GroundTheory.Automorphic.RightCosetSpace.isFundamentalDomain_centralizerLattice (γ : G) (ν : Measure (Subgroup.centralizer {γ}))
    (x : G) : IsFundamentalDomain (centralizerLattice Γ γ)
      {h : Subgroup.centralizer {γ} | (h : G) * x ∈ fundamentalDomain (centralizerIn Γ γ)} ν := by sorry
