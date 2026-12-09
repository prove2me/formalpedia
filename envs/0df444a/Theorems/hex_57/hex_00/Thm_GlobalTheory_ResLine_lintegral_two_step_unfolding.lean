-- Prove2me | Theorems.hex_57.hex_00.Thm_GlobalTheory_ResLine_lintegral_two_step_unfolding
-- name    : GlobalTheory.ResLine.lintegral_two_step_unfolding
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T07:11:59.051151+00:00
-- url     : https://prove2.me/theorems/570060fb-14d2-5527-97d2-ca2b39b81bd8
-- title:
--   Res Line: lintegral two step unfolding
-- statement:
--   The Res Line construction uses the lintegral two step unfolding property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LintegralTwoStepUnfoldingSemidirectLattice.lean#L38-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LintegralTwoStepUnfoldingSemidirectLattice.lean#L38-L87

import Mathlib
import Definitions.hex_a9.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LocallyCompactSpaceAxis
import Definitions.hex_d9.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnimodularAndLintegralUnfoldOfLatticeStatement
import Definitions.hex_23.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralConjEqOfSemidirectLatticeDatumStatement
import Definitions.hex_57.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralTwoStepUnfoldingSemidirectLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology GlobalTheory.ResLine
open scoped ENNReal
open GlobalTheory GlobalTheory.ResLine

theorem GlobalTheory.ResLine.lintegral_two_step_unfolding : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] (N M Λ : Subgroup G) [Countable Λ] (ν : Measure N) (π : Measure M) (DN : Set N) (DM : Set M), SemiLat N M Λ ν π DN DM → ∀ (μ : Measure G) (D : Set G), μ.IsHaarMeasure → IsFundamentalDomain Λ D μ → ∀ φ : G → ℝ≥0∞, Measurable φ → ∫⁻ x in D, ∫⁻ m : M, ∫⁻ u : N, φ (u * m * x) ∂ν ∂π ∂μ = ν DN * π DM * ∫⁻ x, φ x ∂μ := by sorry
