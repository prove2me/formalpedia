-- Prove2me | Theorems.hex_9f.hex_92.Thm_GlobalTheory_CompanionTheory_Ar_PB_BaseEtale_exists_good_form
-- name    : GlobalTheory.CompanionTheory.Ar.PB.BaseEtale.exists_good_form
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T09:22:45.068899+00:00
-- url     : https://prove2.me/theorems/9f921349-37a0-52a2-bf85-a378279571d3
-- title:
--   Base Etale: exists good form
-- statement:
--   The Base Etale construction uses the exists good form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagCoverArithmeticSeventh.lean#L381-L428
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagCoverArithmeticSeventh.lean#L381-L428

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_15.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsImg
import Definitions.hex_4a.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PtsOverPt
import Definitions.hex_5b.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsValueAtOfTorus
import Definitions.hex_a3.hex_df.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AevalNeZeroOfNotMem
import Definitions.hex_ec.hex_d0.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Values
import Definitions.hex_27.hex_51.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverArithmeticSeventh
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.BaseEtale
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {K' : Type} [Fintype K'] {ι' : K' → Type} [∀ k, Fintype (ι' k)] {Ω : Type} [Field Ω]
  {κ : K → K'} {v : (Σ k, ι k) → (Σ k, ι' k)}

theorem GlobalTheory.CompanionTheory.Ar.PB.BaseEtale.exists_good_form [CharZero Ω] (hv : IsBlockMap κ v) (x' : (Σ k, ι' k) → Ω)
    (hle : blockFnField (x' ∘ v) ≤ blockFnField x')
    (hpos : 0 < (blockFnField (x' ∘ v)).relfinrank (blockFnField x')) {t : Ω} (ht : t ∈ blockFnField x') :
    ∃ (E : MRing ι) (a : K → ℕ), IsMultiHomog E a ∧ aeval (x' ∘ v) E ≠ 0 ∧
      ∀ b' ∈ mcPts (mCoordIdeal x'), ∀ wb, SameOrbit wb (b' ∘ v) → ev E wb ≠ 0 → ∀ τ₀, IsValueAt x' t b' τ₀ →
        ∃ (U : Set ((Σ k, ι k) → ℂ)) (ε : ℝ) (r : ((Σ k, ι k) → ℂ) → ℂ), IsOpen U ∧ wb ∈ U ∧ 0 < ε ∧
          AnalyticOnNhd ℂ r U ∧ ∀ b'' ∈ mcPts (mCoordIdeal x'), ∀ w' ∈ U, SameOrbit w' (b'' ∘ v) →
            ∀ τ, IsValueAt x' t b'' τ → ‖τ - τ₀‖ < ε → τ = r w' := by sorry
