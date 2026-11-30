-- Prove2me | Theorems.hex_a0.hex_5d.Thm_GroundTheory_Automorphic_RightCosetSpace_isMulRightInvariant_centralizer
-- name    : GroundTheory.Automorphic.RightCosetSpace.isMulRightInvariant_centralizer
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T10:27:32.816579+00:00
-- url     : https://prove2.me/theorems/a05d6cf0-ca39-5d8e-aa7d-28fcd76aced8
-- title:
--   Right Coset Space: is Mul Right Invariant centralizer
-- statement:
--   The Right Coset Space construction uses the is Mul Right Invariant centralizer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TraceFormulaWeil.lean#L88-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TraceFormulaWeil.lean#L88-L91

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

theorem GroundTheory.Automorphic.RightCosetSpace.isMulRightInvariant_centralizer (γ : Γ)
    (ν : Measure (Subgroup.centralizer {(γ : G)})) [ν.IsHaarMeasure] : ν.IsMulRightInvariant := by sorry
