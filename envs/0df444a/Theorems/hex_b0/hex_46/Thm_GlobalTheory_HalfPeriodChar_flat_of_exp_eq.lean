-- Prove2me | Theorems.hex_b0.hex_46.Thm_GlobalTheory_HalfPeriodChar_flat_of_exp_eq
-- name    : GlobalTheory.HalfPeriodChar.flat_of_exp_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:36:04.554334+00:00
-- url     : https://prove2.me/theorems/b0465bcb-2089-4402-9b81-4e48fd876bc6
-- title:
--   Half Period Char: flat of exp eq
-- statement:
--   The Half Period Char construction uses the flat of exp eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdditivePeriodExponentLinear.lean#L17-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdditivePeriodExponentLinear.lean#L17-L137

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_8e.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditivePeriodExponentLinear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.HalfPeriodChar

theorem GlobalTheory.HalfPeriodChar.flat_of_exp_eq {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {U : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}
    (hτ : IsPeriodMap U τ) (hU : IsPreconnected U) (s : Fl g → E → ℂ) (a : E → Fin g → ℂ)
    (hs : ∀ l ∈ stdLat g, ContinuousOn (s l) U)
    (hadd : ∀ l ∈ stdLat g, ∀ l' ∈ stdLat g, ∀ b ∈ U, s (l + l') b = s l b + s l' b)
    (ha : DifferentiableOn ℂ a U)
    (hexp : ∀ l ∈ stdLat g, ∀ b ∈ U,
      Complex.exp (a b ⬝ᵥ per (τ b) l) = Complex.exp (4 * π * Complex.I * s l b)) :
    ∃ x : Fl g, IsBundleIso U τ (stdLat g)
      (fun l _ => Complex.exp (2 * π * Complex.I * (-(riem x l : ℂ))))
      (fun l P => Complex.exp (2 * π * Complex.I * s l P.1))
      (fun P => Complex.exp (a P.1 ⬝ᵥ P.2 / 2)) := by sorry
