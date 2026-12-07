-- Prove2me | Theorems.hex_5e.hex_28.Thm_PositivityTheory_Rg_Rs_SliceClasses_E_hB_left
-- name    : PositivityTheory.Rg.Rs.SliceClasses.E_hB_left
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:30:35.889572+00:00
-- url     : https://prove2.me/theorems/5e286176-b008-5da8-8a98-0c688b2e0312
-- title:
--   Slice Classes: E h B left
-- statement:
--   The Slice Classes construction uses the E h B left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/SliceTensors/ConstantTermZeroEq.lean#L81-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/SliceTensors/ConstantTermZeroEq.lean#L81-L99

import Definitions.hex_1b.hex_04.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_EContJoin
import Definitions.hex_16.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_ConstantTermZeroEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.CompanionTheory.CTFin
open GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.SliceClasses
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
variable {r s : ℕ}

theorem PositivityTheory.Rg.Rs.SliceClasses.E_hB_left {r₁ : ℕ} (hr₁ : r₁ < r) (m₂ : GA E s) (h : GA E (r + s)) (κ : ℂ) (τs : Finset ℝ) (a : ℝ → ℂ)
    (t : ℝ) (f : GA E (r + s) → ℂ) :
    E_B (fun b : {x : PPos (r + s) {r₁, r} // ¬ IsTop r₁ x} → Ad E => (parGL (joinPos (r := r₁) 0 b) : GA E (r + s)))
      (fun t (m : GA E r) => aT E (r + s) r t * (lev (Ad E) r s (m, m₂) * h)) κ τs a (E_L E (r + s) r₁ t f) =
    E_L E r r₁ t (E_B (fun b : {x : PPos (r + s) {r₁, r} // ¬ IsTop r₁ x} → Ad E =>
        (parGL (joinPos (r := r₁) 0 b) : GA E (r + s)))
      (fun t (m : GA E r) => aT E (r + s) r t * (lev (Ad E) r s (m, m₂) * h)) κ τs a f) := by sorry
