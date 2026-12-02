-- Prove2me | Theorems.hex_9a.hex_2b.Thm_GlobalTheory_T_adapted_frame_ball_coordinate
-- name    : GlobalTheory.T.adapted_frame_ball_coordinate
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T17:34:10.554395+00:00
-- url     : https://prove2.me/theorems/9a2b9e9a-97f0-590a-a502-c0edb1a68915
-- title:
--   T: adapted frame ball coordinate
-- statement:
--   The T construction uses the adapted frame ball coordinate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/AdaptedFrameBallCoordinateStatement.lean#L16-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/AdaptedFrameBallCoordinateStatement.lean#L16-L17

import Mathlib
import Definitions.hex_48.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AdaptedFrameBallCoordinate
import Mathlib
import Definitions.hex_ff.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GroupDict
import Definitions.hex_88.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSheetCover
import Definitions.hex_98.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsProved
import Definitions.hex_eb.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_CountingLowerBound_Assembly
import Definitions.hex_ef.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IntEmbInjective
import Definitions.hex_e0.hex_11.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PPartRealSmul
import Definitions.hex_75.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AdaptedFrameInversePropertiesStatement
import Definitions.hex_17.hex_c9.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AdaptedFrameBallCoordinateStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GroundTheory.Heights₂.Heights.FiniteCovolume GroundTheory.Automorphic GlobalTheory.CompanionTheory.Ar.Cusp.Dict
open scoped ENNReal InnerProductSpace
open scoped ComplexOrder
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.adapted_frame_ball_coordinate : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (Ψ : Type) [Fintype Ψ] (j j' n g : ℕ) (Λ : Type) [AddCommGroup Λ] [Module (𝓞 E) Λ] (F : UnivFam E Ψ j j' n g Λ) (C : LatEmb F) (R : RiemLat E g Λ) (A A₀ : Ψ → Matrix (Fin (j + j')) (Sg j j') ℂ) (τ : Ψ) (W : Matrix (Fin j') (Fin j) ℂ), (∀ u : Matrix (Sg j j') (Sg j j') ℂ, IsSgU u → IsUnit u.toBlocks₁₁.det ∧ IsUnit u.toBlocks₂₂.det ∧ (1 - moebW u 0 * (moebW u 0)ᴴ) * (u.toBlocks₂₂ * u.toBlocks₂₂ᴴ) = 1 ∧ (1 - moebW u 0 * (moebW u 0)ᴴ).PosDef) → (∀ x y : Fin j' → ℂ, R.ip (C.pPart R τ (A τ *ᵥ Sum.elim 0 x)) (C.pPart R τ (A τ *ᵥ Sum.elim 0 y)) = ((2 * C.c : ℝ) : ℂ) * (star x ⬝ᵥ y)) → C.IsAdapted R A → (A₀ τ)ᴴ * C.sgr τ * A₀ τ = sgI j j' → W = moebW (C.cinv (A₀ τ) τ * A τ) 0 → (∀ v : Fin j → ℂ, C.pPart R τ (A₀ τ *ᵥ Sum.elim v (W *ᵥ v)) = 0) ∧ R.gram (fun b : Fin j' => C.pPart R τ (A₀ τ *ᵥ Sum.elim 0 (Pi.single b 1))) * (1 - W * Wᴴ) = ((2 * C.c : ℝ) : ℂ) • (1 : Matrix (Fin j') (Fin j') ℂ) ∧ (1 - W * Wᴴ).PosDef := by sorry
