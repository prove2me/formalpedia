-- Prove2me | Theorems.hex_bb.hex_2c.Thm_GlobalTheory_ColFourier_fourierInt_eq_pi
-- name    : GlobalTheory.ColFourier.fourierInt_eq_pi
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T14:44:28.390307+00:00
-- url     : https://prove2.me/theorems/bb2cca02-a114-55ca-b706-cc29258152dd
-- title:
--   Col Fourier: fourier Int eq pi
-- statement:
--   The Col Fourier construction uses the fourier Int eq pi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MeasurePreservingPiCurry.lean#L101-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MeasurePreservingPiCurry.lean#L101-L109

import Mathlib
import Definitions.hex_cb.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsLocIsoRefl
import Definitions.hex_7b.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FourierTransformInversionLocalFieldPi
import Definitions.hex_8e.hex_19.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MeasurePreservingPiCurry
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.SplitFlip
open scoped Topology
noncomputable section
open GlobalTheory GlobalTheory.ColFourier
variable {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {A C : Type*} [Fintype A] [DecidableEq C]
variable [MeasurableSpace k] [BorelSpace k]

theorem GlobalTheory.ColFourier.fourierInt_eq_pi (ψ : AddChar k Circle) (m : Measure k) [SigmaFinite m] (P : Finset C)
    (Φ : Matrix A C k → ℂ) (Y : Matrix A C k) :
    fourierInt ψ m P Φ Y = ∫ x : (_ : A) × P → k, Φ (setCols P Y (Matrix.of fun i j => x ⟨i, j⟩)) *
      (ψ (x ⬝ᵥ fun p => Y p.1 p.2) : ℂ) ∂(Measure.pi fun _ => m) := by sorry
