-- Prove2me | Theorems.hex_d3.hex_d6.Thm_GlobalTheory_CompanionTheory_Ar_PB_FibreCount_step_prop
-- name    : GlobalTheory.CompanionTheory.Ar.PB.FibreCount.step_prop
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:09:47.537562+00:00
-- url     : https://prove2.me/theorems/d3d609bc-f522-5159-b29c-71a61e382e42
-- title:
--   Fibre Count: step prop
-- statement:
--   The Fibre Count construction uses the step prop property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagCoverArithmeticFifth.lean#L268-L293
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagCoverArithmeticFifth.lean#L268-L293

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_ff.hex_77.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SameOrbitRefl
import Definitions.hex_15.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsImg
import Definitions.hex_b5.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlockDiagonalMinorVanishingStatement
import Definitions.hex_a5.hex_16.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagModelBaseProjectionPointsStatement
import Definitions.hex_1e.hex_08.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverArithmeticFirstStatement
import Definitions.hex_db.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverArithmeticThirdStatement
import Definitions.hex_4a.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PtsOverPt
import Definitions.hex_e2.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCoordConeArithVar
import Definitions.hex_ec.hex_d0.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Values
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_55.hex_11.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverArithmeticFifth
import Theorems.hex_e7.hex_12.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovMap_LocImg_An_LocAn_det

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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FibreCount
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {y : (Σ k, ι k) → Φ}
  {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N j : ℕ} {K' : Type} [Fintype K'] {ι' : K' → Type} [∀ k, Fintype (ι' k)]
  {Φ' : Type} [Field Φ'] {y' : (Σ k, ι' k) → Φ'}

theorem GlobalTheory.CompanionTheory.Ar.PB.FibreCount.step_prop {M : FlagModel y Ψ N j} {M' : FlagModel y' Ψ N j} {F : FrameData ι Ψ N M.Ω M.blk}
    (hF : M.IsFrame F) {β : (Σ k, baseIdx ι M.blk k) → ℂ} (hβ : β ∈ mcPts (mCoordIdeal M.x))
    (hgβ : M.GoodAt F (mCoordIdeal β)) {p : Ψ × Fin N} {k : K} (hk : M.blk p = some k)
    (hpr : IsProperStep N j p.2) {T h₁ h₂ : Matrix (Fin N) (Fin N) ℂ} (hT : IsBlockDiag j T ∧ T.det ≠ 0)
    (b₁ : IsBlockDiag j h₁) (b₂ : IsBlockDiag j h₂) {c e₁ e₂ : ℂ} (he₁ : e₁ ≠ 0)
    (hm : ∀ m : ι k, e₁ * ∑ I, valAt M.x (F.u ⟨k, m⟩ I) β * minorIJ (T * h₁) I (stepCols N j p.2) =
      c * (e₂ * ∑ I, valAt M.x (F.u ⟨k, m⟩ I) β * minorIJ (T * h₂) I (stepCols N j p.2))) (I : Finset (Fin N)) :
    minorIJ h₁ I (stepCols N j p.2) = (c * e₂ / e₁) * minorIJ h₂ I (stepCols N j p.2) := by sorry
