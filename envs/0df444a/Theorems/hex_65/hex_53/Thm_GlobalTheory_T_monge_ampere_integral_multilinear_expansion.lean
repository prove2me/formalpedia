-- Prove2me | Theorems.hex_65.hex_53.Thm_GlobalTheory_T_monge_ampere_integral_multilinear_expansion
-- name    : GlobalTheory.T.monge_ampere_integral_multilinear_expansion
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:33:22.716752+00:00
-- url     : https://prove2.me/theorems/655314bb-5d13-431b-916c-490822ce6f9a
-- title:
--   T: monge ampere integral multilinear expansion
-- statement:
--   The T construction uses the monge ampere integral multilinear expansion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/MongeAmpereIntegralMultilinearExpansionStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/MongeAmpereIntegralMultilinearExpansionStatement.lean#L9-L10

import Mathlib
import Definitions.hex_f4.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MongeAmpereIntegralMultilinearExpansion
import Definitions.hex_8b.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsTwiceDifferentiableAt
import Definitions.hex_19.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_CompRightEqZero
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_75.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MongeAmpereIntegralMultilinearExpansionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights
open scoped ComplexOrder
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.monge_ampere_integral_multilinear_expansion : ∀ (e : ℕ) (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] (A : FinHolAtlas e X) (σ : Type) [Fintype σ] (U : Set X) (P : σ → LocPot X) (c : Fin e → σ → ℝ) (g : X → ℝ), IsNull A Uᶜ → (∀ a, ∀ x ∈ U, IsTwiceDifferentiableAt A (P a) x) → (∀ w : Fin e → σ, MIntegrable A (fun i => P (w i)) g) → MIntegrable A (fun i => sumPot (c i) P) g ∧ mInt A (fun i => sumPot (c i) P) g = ∑ w : Fin e → σ, (∏ i, c i (w i)) * mInt A (fun i => P (w i)) g := by sorry
