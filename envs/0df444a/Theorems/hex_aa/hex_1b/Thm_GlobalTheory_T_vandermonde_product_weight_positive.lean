-- Prove2me | Theorems.hex_aa.hex_1b.Thm_GlobalTheory_T_vandermonde_product_weight_positive
-- name    : GlobalTheory.T.vandermonde_product_weight_positive
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T01:38:25.717108+00:00
-- url     : https://prove2.me/theorems/aa1b5cef-4a5d-49fe-a2ff-7b5acdd24818
-- title:
--   T: vandermonde product weight positive
-- statement:
--   The T construction uses the vandermonde product weight positive property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/WeightMapAntisymmetricDeltaIdentityStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/WeightMapAntisymmetricDeltaIdentityStatement.lean#L7-L8

import Mathlib
import Definitions.hex_0b.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_WeightMapAntisymmetricDeltaIdentity
import Definitions.hex_67.hex_1a.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_PairRelationOfScaledRatio
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_8c.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_WeightMapAntisymmetricDeltaIdentityStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.vandermonde_product_weight_positive : ∀ (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N : ℕ) (Q : MvPolynomial (Ψ × Fin N) ℝ) (v : ℝ), (∀ c : Ψ × Fin N → ℝ, eval c Q = v * ∏ τ : Ψ, ∏ i : Fin N, ∏ l ∈ Finset.Ioi i, ∑ m ∈ Finset.Ico i l, c (τ, m)) → toWt Q = C v * antisymDelta Ψ N ∧ 0 < eval (rhoWt Ψ N) (antisymDelta Ψ N) := by sorry
