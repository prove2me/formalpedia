-- Prove2me | Theorems.hex_8f.hex_49.Thm_RootFieldNumerics_decomposition_power_sums_top_degree
-- name    : RootFieldNumerics.decomposition_power_sums_top_degree
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T23:59:38.0661+00:00
-- url     : https://prove2.me/theorems/8f49b557-9e45-4b11-a4f5-fbec7e33453b
-- title:
--   Root Field Numerics: decomposition power sums top degree
-- statement:
--   The Root Field Numerics construction uses the decomposition power sums top degree property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/DecompositionPowerSumsTopDegree.lean#L24-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/DecompositionPowerSumsTopDegree.lean#L24-L31

import Mathlib
import Definitions.hex_3c.hex_a3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_CompactGapsGE
import Definitions.hex_fb.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_PCoinvAboveTopGeneral
import Definitions.hex_76.hex_1d.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_PCoinvAboveTop
import Definitions.hex_1b.hex_5d.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_PCoinvIdealComponent
import Definitions.hex_e9.hex_7e.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_PCoinvIdealRepresentation
import Definitions.hex_f8.hex_be.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_PCoinvMonomialReduction
import Definitions.hex_09.hex_f3.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_PCoinvPolynomialReduction
import Definitions.hex_c9.hex_54.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_PCoinvStaircaseComponent
import Definitions.hex_fe.hex_dc.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_PCoinvStaircaseDegree
import Definitions.hex_a1.hex_f5.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_PCoinvStepReduction
import Definitions.hex_c5.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_PHomogeneousComponentMul
import Definitions.hex_b4.hex_2f.Def_Development_WeilBound_CoreStatements_FlagImmersions_DecompositionPowerSumsTopDegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Filter Topology GlobalTheory.CompanionTheory.Ar.Top

theorem RootFieldNumerics.decomposition_power_sums_top_degree : ∀ (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N : ℕ) (F : RP Ψ N), 2 ≤ N → F.IsHomogeneous (dimFl Ψ N + 1) → ∃ Q : Ψ → ℕ → RP Ψ N, (∀ τ k, 1 ≤ k → k ≤ N → (Q τ k).IsHomogeneous (dimFl Ψ N + 1 - k)) ∧ F = ∑ τ, ∑ k ∈ Finset.Icc 1 N, pk τ k * Q τ k := by sorry
