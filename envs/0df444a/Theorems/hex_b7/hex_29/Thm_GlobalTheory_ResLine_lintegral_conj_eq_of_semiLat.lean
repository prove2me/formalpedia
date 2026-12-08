-- Prove2me | Theorems.hex_b7.hex_29.Thm_GlobalTheory_ResLine_lintegral_conj_eq_of_semiLat
-- name    : GlobalTheory.ResLine.lintegral_conj_eq_of_semiLat
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T04:23:20.691907+00:00
-- url     : https://prove2.me/theorems/b7290bc8-9710-5621-b525-d798cb7cba10
-- title:
--   Res Line: lintegral conj eq of semi Lat
-- statement:
--   The Res Line construction uses the lintegral conj eq of semi Lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LintegralConjEqOfSemidirectLatticeDatum.lean#L44-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LintegralConjEqOfSemidirectLatticeDatum.lean#L44-L72

import Mathlib
import Definitions.hex_a9.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LocallyCompactSpaceAxis
import Definitions.hex_2a.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapMulRightEqOfFundamentalDomain
import Definitions.hex_11.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralConjEqOfSemidirectLatticeDatum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology GlobalTheory.ResLine
open scoped ENNReal NNReal
open GlobalTheory GlobalTheory.ResLine

theorem GlobalTheory.ResLine.lintegral_conj_eq_of_semiLat : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] (N M Λ : Subgroup G) [Countable Λ] (ν : Measure N) (π : Measure M) (DN : Set N) (DM : Set M), SemiLat N M Λ ν π DN DM → ∀ m ∈ M, ∀ f : G → ℝ≥0∞, Measurable f → ∫⁻ u : N, f (m * u * m⁻¹) ∂ν = ∫⁻ u : N, f u ∂ν := by sorry
