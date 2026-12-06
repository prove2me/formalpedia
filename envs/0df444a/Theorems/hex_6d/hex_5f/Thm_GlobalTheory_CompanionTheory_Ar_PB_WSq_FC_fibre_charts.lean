-- Prove2me | Theorems.hex_6d.hex_5f.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_FC_fibre_charts
-- name    : GlobalTheory.CompanionTheory.Ar.PB.WSq.FC.fibre_charts
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T02:24:26.1679+00:00
-- url     : https://prove2.me/theorems/6d5f6c81-a99c-58ac-83f8-a4b0ea656d2e
-- title:
--   FC: fibre charts
-- statement:
--   The FC construction uses the fibre charts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagAdjacentRowsDimension.lean#L28-L302
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagAdjacentRowsDimension.lean#L28-L302

import Mathlib
import Definitions.hex_cb.hex_60.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BasePartFlagPt
import Definitions.hex_8b.hex_98.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsClosedSectionBoundaryStatement
import Definitions.hex_af.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogResolutionFunctorialHolomorphic
import Definitions.hex_cf.hex_26.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagDimensionComplementEquivStatement
import Definitions.hex_04.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LowerUnipotentFamilyAnalyticStatement
import Definitions.hex_35.hex_28.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAnalyticSpaceNonemptyStatement
import Definitions.hex_28.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentTwistedResolutionThirdStatement
import Definitions.hex_b9.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAnalyticProjectionBijectiveStatement
import Definitions.hex_9a.hex_40.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BaseVectorPropertiesStatement
import Definitions.hex_d7.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LowerUnipotentOrbitEqualityStatement
import Definitions.hex_3e.hex_69.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentTwistedResolutionFifthStatement
import Definitions.hex_e4.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAnalyticPluckerColumnSwapStatement
import Definitions.hex_77.hex_31.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentTwistedResolutionFourthStatement
import Definitions.hex_6d.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_NullSetImageUnderHoloMapStatement
import Definitions.hex_15.hex_96.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAnalyticBadLocusNullStatement
import Definitions.hex_6b.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentTwistedResolutionSeventhStatement
import Definitions.hex_e1.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentRowsDimension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open GlobalTheory.CompanionTheory.Ar.PB.WSq
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WSq.FC
set_option maxHeartbeats 4000000

theorem GlobalTheory.CompanionTheory.Ar.PB.WSq.FC.fibre_charts : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Φ : Type) [Field Φ] (y : (Σ k, ι k) → Φ) (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N j : ℕ) (M : FlagModel y Ψ N j) (n d : ℕ) (BM : BaseMetric M n) (FA : FlagAn BM d) (τ : Ψ) (a b : Fin N) (k₀ : K) (ca cb : Fin N), (b : ℕ) = a + 1 → ((b : ℕ) < j ∨ j ≤ (a : ℕ)) → M.blk (τ, a) = some k₀ → (ca : ℕ) = lastCol N j a → (cb : ℕ) = ca + 1 → d + 1 = n + Fintype.card Ψ * (j.choose 2 + (N - j).choose 2) → ∀ (RW : AnLogRes (mCoordIdeal (M.wCo (τ, a) k₀ ca cb RatFunc.X)) ⊤ (d + 2)) (q : Fin 2 → RW.X → FA.S.X), (∀ i, HoloMap RW.A FA.S.A (q i)) → (∀ x x₀, FA.Re.π x₀ = q 0 x → SameOrbit (FA.Re.R.lift x₀ x₀) (fstPt k₀ (RW.lift x x))) → (∀ x x₀, FA.Re.π x₀ = q 1 x → SameOrbit (FA.Re.R.lift x₀ x₀) (sndPt k₀ (RW.lift x x))) → (Function.Injective fun w => (q 0 w, q 1 w)) → ∃ (U B : ℕ → Set (Fin d → ℂ)) (G : ℕ → (Fin d → ℂ) → Matrix (Fin 2) (Fin 2) ℂ) (ΦY : ℕ → (Fin (d + 1) → ℂ) → FA.S.X) (ΦW : ℕ → (Fin (d + 2) → ℂ) → RW.X), (∀ m, IsOpen (U m)) ∧ (∀ m, MeasurableSet (B m) ∧ B m ⊆ U m) ∧ IsParamCover FA.S.A (fun m => {z | Fin.tail z ∈ U m}) (fun m => {z | Fin.tail z ∈ B m}) ΦY ∧ IsParamCover RW.A (fun m => {z | Fin.tail (Fin.tail z) ∈ U m}) (fun m => {z | Fin.tail (Fin.tail z) ∈ B m}) ΦW ∧ (∀ m (z : Fin (d + 1) → ℂ), Fin.tail z ∈ U m → ΦY m z ∉ bdry FA.S.s) ∧ ∀ m, IsFibreChart FA τ a ca cb q (U m) (G m) (ΦY m) (ΦW m) := by sorry
