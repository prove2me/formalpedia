-- Prove2me | Theorems.hex_96.hex_95.Thm_GlobalTheory_HodgeHoriz_diagVal_horizForm
-- name    : GlobalTheory.HodgeHoriz.diagVal_horizForm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T13:01:59.284924+00:00
-- url     : https://prove2.me/theorems/9695f2c3-ec46-5a1e-b330-a8a761718c4d
-- title:
--   Hodge Horiz: diag Val horiz Form
-- statement:
--   The Hodge Horiz construction uses the diag Val horiz Form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeFrameFlagCurvature.lean#L87-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeFrameFlagCurvature.lean#L87-L97

import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
import Definitions.hex_2b.hex_b4.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HermitianCurvatureForms
import Definitions.hex_c0.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeFrameFlagCurvature
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex ComplexConjugate GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HodgeFrameGram
open scoped ComplexOrder ContDiff
open GlobalTheory GlobalTheory.HodgeHoriz

theorem GlobalTheory.HodgeHoriz.diagVal_horizForm {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {ι : Type}
    [Fintype ι] {n : ℕ} (H : (ι → ℂ) → Matrix (Fin n) (Fin n) ℂ) (π : E → ι → ℂ)
    (e : E → Matrix (Fin n) (Fin n) ℂ) (lam : Fin n → ℝ) (y ξ : E) (x : Fin n → ℝ)
    (hx : ∀ i, curvDiag H π e i y ξ ξ = x i) :
    diagVal (horizForm H π e lam y) ξ = -((2 * Real.pi)⁻¹ * ∑ i, lam i * x i) := by sorry
