-- Prove2me | Theorems.hex_5c.hex_8c.Thm_GlobalTheory_JSW_MirCinf_secMatInf_main
-- name    : GlobalTheory.JSW.MirCinf.secMatInf_main
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T03:10:40.461983+00:00
-- url     : https://prove2.me/theorems/5c8ca667-2008-536f-a12f-150e8cb184b2
-- title:
--   Mir Cinf: sec Mat Inf main
-- statement:
--   The Mir Cinf construction uses the sec Mat Inf main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanSectionMatrixInvertibleLevelReduction.lean#L64-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanSectionMatrixInvertibleLevelReduction.lean#L64-L84

import Mathlib
import Definitions.hex_df.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OnMatInfOfIsUnit
import Definitions.hex_05.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecMatEqAdd
import Definitions.hex_42.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanSectionMatrixInvertibleLevelReduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep GlobalTheory.JSW GlobalTheory.JSW.MirCinf MeasureTheory
open scoped FourierTransform ContDiff
noncomputable section
open GlobalTheory GlobalTheory.JSW GlobalTheory.JSW.MirCinf
variable {E : Type} [Field E] [NumberField E] {n : ℕ}

theorem GlobalTheory.JSW.MirCinf.secMatInf_main : ∀ (E : Type) [Field E] [NumberField E] (n : ℕ) (ρ : Fin n) (j : InfinitePlace E → Fin n), (∀ w, j w ≤ ρ) → (∀ v : Fin n → Cinf E, (∀ w, v (j w) w ≠ 0) → IsUnit (Matrix.of (secMatInf ρ j v)) ∧ toGLInf (Matrix.of (secMatInf ρ j v)) ∈ levSetInf E n (ρ + 1)) ∧ (∀ g ∈ levSetInf E n (ρ + 1), (∀ w, rowCutInf ρ (g : Matrix (Fin n) (Fin n) (Cinf E)) (j w) w ≠ 0) → g * (toGLInf (Matrix.of (secMatInf ρ j (rowCutInf ρ (g : Matrix (Fin n) (Fin n) (Cinf E))))))⁻¹ ∈ levSetInf E n ρ) ∧ ∃ L : (Fin n → Cinf E) →L[ℝ] (Fin n → Fin n → Cinf E), ∀ v, secMatInf ρ j v = secMatInf ρ j 0 + L v := by sorry
