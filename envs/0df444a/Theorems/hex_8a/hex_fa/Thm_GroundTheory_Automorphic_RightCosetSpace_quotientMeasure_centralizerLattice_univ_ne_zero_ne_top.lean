-- Prove2me | Theorems.hex_8a.hex_fa.Thm_GroundTheory_Automorphic_RightCosetSpace_quotientMeasure_centralizerLattice_univ_ne_zero_ne_top
-- name    : GroundTheory.Automorphic.RightCosetSpace.quotientMeasure_centralizerLattice_univ_ne_zero_ne_top
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:26:11.355124+00:00
-- url     : https://prove2.me/theorems/8afaeee3-cbd6-5854-b38a-c1c60e5e9e25
-- title:
--   Right Coset Space: quotient Measure centralizer Lattice univ ne zero ne top
-- statement:
--   The Right Coset Space construction uses the quotient Measure centralizer Lattice univ ne zero ne top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TraceFormulaWeil.lean#L93-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TraceFormulaWeil.lean#L93-L101

import Mathlib
import Definitions.hex_90.hex_a2.Def_GroundTheory_AutomorphicForms_TraceFormulaCentralizer
import Definitions.hex_99.hex_da.Def_GroundTheory_AutomorphicForms_TraceFormulaWeil
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology Filter Set Function
open scoped ENNReal NNReal Pointwise
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.RightCosetSpace
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (Γ : Subgroup G) [DiscreteTopology Γ] [CompactSpace (RightCosetSpace Γ)]

theorem GroundTheory.Automorphic.RightCosetSpace.quotientMeasure_centralizerLattice_univ_ne_zero_ne_top (γ : Γ)
    (ν : Measure (Subgroup.centralizer {(γ : G)})) [ν.IsHaarMeasure] :
    quotientMeasure (centralizerLattice Γ (γ : G)) ν univ ≠ 0 ∧
      quotientMeasure (centralizerLattice Γ (γ : G)) ν univ ≠ ∞ := by sorry
