-- Prove2me | Theorems.hex_b1.hex_30.Thm_GlobalTheory_CompanionTheory_Ar_PB_FA_Flat_val_local
-- name    : GlobalTheory.CompanionTheory.Ar.PB.FA.Flat.val_local
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T09:07:13.653502+00:00
-- url     : https://prove2.me/theorems/b1306a78-99ce-579f-994e-a0655ff6a5d5
-- title:
--   Flat: val local
-- statement:
--   The Flat construction uses the val local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/EvalNeZeroOfNotMem.lean#L131-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/EvalNeZeroOfNotMem.lean#L131-L171

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_7f.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PartialFlagBlocks
import Definitions.hex_35.hex_78.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagPotentialBlockDecomposition
import Definitions.hex_c6.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SamePotBlock
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_a2.hex_d0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedC
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_e2.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCoordConeArithVar
import Definitions.hex_94.hex_24.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_EvalNeZeroOfNotMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FA GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FA GlobalTheory.CompanionTheory.Ar.PB.FA.Flat
variable {Kb : Type} [Fintype Kb] {ιb : Kb → Type} [∀ k, Fintype (ιb k)] {Ω : Type} [Field Ω]

theorem GlobalTheory.CompanionTheory.Ar.PB.FA.Flat.val_local {n : ℕ} {x : (Σ k, ιb k) → Ω} (Rb : AnLogRes (mCoordIdeal x) ⊤ n) (b₀ : Rb.X) {s : Ω}
    (hs0 : s ≠ 0) (hs : RegAt x (mCoordIdeal (Rb.lift b₀ b₀)) s)
    (hs' : RegAt x (mCoordIdeal (Rb.lift b₀ b₀)) s⁻¹) :
    ∃ (V : Set Rb.X) (f : Rb.X → ℂ), IsOpen V ∧ b₀ ∈ V ∧ Rb.A.HoloOn V f ∧ (∀ b ∈ V, f b ≠ 0) ∧
      ∀ b ∈ V, ∀ z, SameOrbit z (Rb.lift b b) → valAt x s z = f b := by sorry
