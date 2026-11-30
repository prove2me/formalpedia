-- Prove2me | Theorems.hex_6a.hex_9d.Thm_GlobalTheory_FamilyFourier_Decay_coef_eq_shift
-- name    : GlobalTheory.FamilyFourier.Decay.coef_eq_shift
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:40:42.720552+00:00
-- url     : https://prove2.me/theorems/6a9d50ee-e275-4ad2-b82b-55e68051b31f
-- title:
--   Decay: coef eq shift
-- statement:
--   The Decay construction uses the coef eq shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FourierCoefficientExponentialDecayLocal.lean#L17-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FourierCoefficientExponentialDecayLocal.lean#L17-L33

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_20.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChSingle
import Definitions.hex_04.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_NormLeTsumOfCubeFourierCoeffLe
import Definitions.hex_43.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FourierCoefficientExponentialDecayLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.FamilyFourier
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.FamilyFourier GlobalTheory.FamilyFourier.Decay

theorem GlobalTheory.FamilyFourier.Decay.coef_eq_shift {E : Type} {g : ℕ} (h : Pt E g → ℂ) (b : E)
    (hd : Differentiable ℂ (fun z => h (b, z)))
    (hp : ∀ z, ∀ i : Fin g, h (b, z + Pi.single i 1) = h (b, z)) (n : Fin g → ℤ)
    (w : Fin g → ℂ) :
    coef h n b = ∫ x in Set.Icc (0 : Fin g → ℝ) 1,
      h (b, (fun i => (x i : ℂ)) + w) * ch (-n) ((fun i => (x i : ℂ)) + w) := by sorry
