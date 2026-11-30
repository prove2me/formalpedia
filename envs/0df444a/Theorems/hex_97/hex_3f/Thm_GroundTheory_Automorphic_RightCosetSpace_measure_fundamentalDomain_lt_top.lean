-- Prove2me | Theorems.hex_97.hex_3f.Thm_GroundTheory_Automorphic_RightCosetSpace_measure_fundamentalDomain_lt_top
-- name    : GroundTheory.Automorphic.RightCosetSpace.measure_fundamentalDomain_lt_top
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T09:57:16.199063+00:00
-- url     : https://prove2.me/theorems/973ff5db-69dd-5858-812a-8b0c0a8ce305
-- title:
--   Right Coset Space: measure fundamental Domain lt top
-- statement:
--   The Right Coset Space construction uses the measure fundamental Domain lt top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TraceFormulaGeometric.lean#L88-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TraceFormulaGeometric.lean#L88-L90

import Mathlib
import Definitions.hex_51.hex_c4.Def_GroundTheory_AutomorphicForms_KernelTrace
import Definitions.hex_3e.hex_39.Def_GroundTheory_AutomorphicForms_TraceFormulaConvolution
import Definitions.hex_5a.hex_8a.Def_GroundTheory_AutomorphicForms_TraceFormulaGeometric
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
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (Γ : Subgroup G) [DiscreteTopology Γ]
variable (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
variable [CompactSpace (RightCosetSpace Γ)]
omit [μ.IsMulRightInvariant]

theorem GroundTheory.Automorphic.RightCosetSpace.measure_fundamentalDomain_lt_top : μ (fundamentalDomain Γ) < ∞ := by sorry
