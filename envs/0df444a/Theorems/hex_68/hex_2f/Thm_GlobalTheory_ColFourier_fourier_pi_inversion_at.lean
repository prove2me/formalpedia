-- Prove2me | Theorems.hex_68.hex_2f.Thm_GlobalTheory_ColFourier_fourier_pi_inversion_at
-- name    : GlobalTheory.ColFourier.fourier_pi_inversion_at
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T15:00:09.582348+00:00
-- url     : https://prove2.me/theorems/682fe556-f984-574e-9866-203803cad6fc
-- title:
--   Col Fourier: fourier pi inversion at
-- statement:
--   The Col Fourier construction uses the fourier pi inversion at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PartialColumnFourierInversionSchwartzBruhat.lean#L9-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PartialColumnFourierInversionSchwartzBruhat.lean#L9-L30

import Mathlib
import Definitions.hex_8e.hex_19.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MeasurePreservingPiCurry
import Definitions.hex_b0.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PartialColumnFourierInversionSchwartzBruhat
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi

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

theorem GlobalTheory.ColFourier.fourier_pi_inversion_at {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] [MeasurableSpace k] [BorelSpace k] {n : Type*} [Fintype n] [DecidableEq n]
    {ψ : AddChar k Circle} {c : kˣ} {ν : Measure k} (h : HasConductor ψ c) (hν : IsSelfDual ψ ν)
    {g : (n → k) → ℂ} (hg : g ∈ SB (n → k)) (a : n → k) :
    ∫ y : n → k, (∫ x, g x * (ψ (x ⬝ᵥ y) : ℂ) ∂(Measure.pi fun _ => ν)) * (ψ⁻¹ (y ⬝ᵥ a) : ℂ)
      ∂(Measure.pi fun _ => ν) = g a := by sorry
