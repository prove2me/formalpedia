-- Prove2me | Theorems.hex_71.hex_f4.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_abelianPart_height_linear
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.abelianPart_height_linear
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T11:17:13.304624+00:00
-- url     : https://prove2.me/theorems/71f406f8-21f0-5111-ada0-47b4ed764c59
-- title:
--   Cusp: abelian Part height linear
-- statement:
--   The Cusp construction uses the abelian Part height linear property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/AbelianPartHeightLinear.lean#L216-L293
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/AbelianPartHeightLinear.lean#L216-L293

import Mathlib
import Definitions.hex_f5.hex_30.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsAdapted
import Definitions.hex_4d.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_NormalizedDegreeOrthogonalSumStatement
import Definitions.hex_fd.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_Slopes_PCanonicalFiltration
import Definitions.hex_1d.hex_be.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_DegreeTopEqArithDegree
import Definitions.hex_3e.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_CountingLowerBound_PInteriorDichotomy
import Definitions.hex_34.hex_41.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ClearDenominatorsLattice
import Definitions.hex_2c.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AbelianPartHeightLinear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open NumberField GlobalTheory.CompanionTheory.Ar GroundTheory.Heights₂.Heights Polynomial

theorem GlobalTheory.CompanionTheory.Ar.Cusp.abelianPart_height_linear :
    ∀ C₀ : ℝ, 0 ≤ C₀ → ∃ C : ℝ, 0 ≤ C ∧ ∀ (E L Ψ : Type) [Field E] [NumberField E] [Field L] [NumberField L] [Fintype Ψ] (V : Type) [AddCommGroup V] [Module L V] [Module (𝓞 L) V] [IsScalarTower (𝓞 L) L V] (A : LinPt E L Ψ V) (lab lab' : Ψ → Ψ ⊕ Ψ) (m N : ℕ) (La : ℝ), 2 * Fintype.card Ψ = Module.finrank ℚ E → ((lab = Sum.inl ∧ lab' = Sum.inr) ∨ (lab = Sum.inr ∧ lab' = Sum.inl)) → 1 ≤ Fintype.card Ψ * m → 1 ≤ La → ((Fintype.card Ψ * N : ℕ) : ℝ) ≤ Real.exp La → Module.finrank (𝓞 L) A.Bq.carrier ≤ Fintype.card Ψ * N → (∀ τ, A.Bq.rank (A.img (lab τ)) ≤ m) → A.Bq.slopeMax ≤ ((C₀ * Real.log (2 + Module.finrank (𝓞 L) A.Bq.carrier + max (-A.Bq.normDegree ⊤) 0) : ℝ) : EReal) → (∀ τ, |A.Bq.normDegree (A.img (lab τ)) - A.Bq.normDegree (A.img (lab' τ))| ≤ C₀ * N * La) → ∑ τ, A.Bq.normDegree (A.img (lab τ)) ≤ C * (Fintype.card Ψ * m) * La := by sorry
