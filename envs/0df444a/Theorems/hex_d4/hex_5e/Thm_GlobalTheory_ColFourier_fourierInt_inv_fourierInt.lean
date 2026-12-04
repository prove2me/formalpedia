-- Prove2me | Theorems.hex_d4.hex_5e.Thm_GlobalTheory_ColFourier_fourierInt_inv_fourierInt
-- name    : GlobalTheory.ColFourier.fourierInt_inv_fourierInt
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T15:00:23.14197+00:00
-- url     : https://prove2.me/theorems/d45ed874-2538-5769-a965-c8811cd52a26
-- title:
--   Col Fourier: fourier Int inv fourier Int
-- statement:
--   The Col Fourier construction uses the fourier Int inv fourier Int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PartialColumnFourierInversionSchwartzBruhat.lean#L32-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PartialColumnFourierInversionSchwartzBruhat.lean#L32-L57

import Mathlib
import Definitions.hex_8e.hex_19.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MeasurePreservingPiCurry
import Definitions.hex_b0.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PartialColumnFourierInversionSchwartzBruhat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.SplitFlip GlobalTheory.ColFourier
noncomputable section
open GlobalTheory GlobalTheory.ColFourier

theorem GlobalTheory.ColFourier.fourierInt_inv_fourierInt : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [MeasurableSpace k] [BorelSpace k] (A C : Type) [Fintype A] [DecidableEq A] [DecidableEq C] (ψ : AddChar k Circle) (m : Measure k), HasConductor ψ 1 → IsUnitVol m → ∀ (P : Finset C), ∀ Ξ ∈ SB (Matrix A C k), fourierInt ψ⁻¹ m P (fourierInt ψ m P Ξ) = Ξ := by sorry
