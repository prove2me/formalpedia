-- Prove2me | Theorems.hex_70.hex_a4.Thm_GlobalTheory_T_cusp_weight_invariant_under_conjugation
-- name    : GlobalTheory.T.cusp_weight_invariant_under_conjugation
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:51:25.207704+00:00
-- url     : https://prove2.me/theorems/70a473cb-7642-5652-95f9-03b66498ab73
-- title:
--   T: cusp weight invariant under conjugation
-- statement:
--   The T construction uses the cusp weight invariant under conjugation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/CuspWeightInvariantUnderConjugationStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/CuspWeightInvariantUnderConjugationStatement.lean#L9-L10

import Mathlib
import Definitions.hex_b5.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CuspWeightInvariantUnderConjugation
import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_6f.hex_21.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CuspWeightInvariantUnderConjugationStatement
import Theorems.hex_06.hex_3a.Thm_GlobalTheory_CompanionTheory_Relay_cusp_weight_invariant_under_conjugation

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.Regular
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.cusp_weight_invariant_under_conjugation : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (g : ℕ) (Λ : Type) [AddCommGroup Λ] [Module (𝓞 E) Λ] (Ψ : Type) [Fintype Ψ] (R : RiemLat E g Λ) (σ : Ψ → (𝓞 E →+* ℂ)), IsCMFam σ → R.cuspW (fun τ => (starRingEnd ℂ).comp (σ τ)) = R.cuspW σ ∧ ∃ R' : RiemLat E g Λ, (∀ v, R'.P v = star (R.P v)) ∧ R'.Hm = R.Hm.map (starRingEnd ℂ) ∧ (∀ a x, R'.B a (star x) = star (R.B a x)) ∧ R'.cuspW (fun τ => (starRingEnd ℂ).comp (σ τ)) = R.cuspW σ := by sorry
