-- Prove2me | Theorems.hex_c2.hex_8c.Thm_GlobalTheory_CompanionTheory_Ar_PB_toWt_eq_C_mul_antisymDelta
-- name    : GlobalTheory.CompanionTheory.Ar.PB.toWt_eq_C_mul_antisymDelta
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:10:59.281117+00:00
-- url     : https://prove2.me/theorems/c28cb944-dac3-545a-9bc4-3c0b4c3557e3
-- title:
--   PB: to Wt eq C mul antisym Delta
-- statement:
--   The PB construction uses the to Wt eq C mul antisym Delta property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/WeightMapAntisymmetricDeltaIdentity.lean#L10-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/WeightMapAntisymmetricDeltaIdentity.lean#L10-L14

import Mathlib
import Definitions.hex_67.hex_1a.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_PairRelationOfScaledRatio
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_37.hex_1d.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XPolyDelta
import Definitions.hex_0b.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_WeightMapAntisymmetricDeltaIdentity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB

theorem GlobalTheory.CompanionTheory.Ar.PB.toWt_eq_C_mul_antisymDelta :
    ∀ (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N : ℕ) (Q : MvPolynomial (Ψ × Fin N) ℝ) (v : ℝ),
      (∀ c : Ψ × Fin N → ℝ, eval c Q = v * ∏ τ : Ψ, ∏ i : Fin N, ∏ l ∈ Finset.Ioi i, ∑ m ∈ Finset.Ico i l, c (τ, m)) →
      toWt Q = C v * antisymDelta Ψ N ∧ 0 < eval (rhoWt Ψ N) (antisymDelta Ψ N) := by sorry
