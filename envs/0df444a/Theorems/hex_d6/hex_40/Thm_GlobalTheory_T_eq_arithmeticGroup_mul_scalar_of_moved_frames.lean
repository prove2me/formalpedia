-- Prove2me | Theorems.hex_d6.hex_40.Thm_GlobalTheory_T_eq_arithmeticGroup_mul_scalar_of_moved_frames
-- name    : GlobalTheory.T.eq_arithmeticGroup_mul_scalar_of_moved_frames
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:26:30.108865+00:00
-- url     : https://prove2.me/theorems/d640ba5b-d568-5a96-be6c-9062a2392e36
-- title:
--   T: eq arithmetic Group mul scalar of moved frames
-- statement:
--   The T construction uses the eq arithmetic Group mul scalar of moved frames property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqArithmeticGroupMulScalarOfMovedFramesStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqArithmeticGroupMulScalarOfMovedFramesStatement.lean#L7-L8

import Mathlib
import Definitions.hex_9d.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqArithmeticGroupMulScalarOfMovedFrames
import Definitions.hex_65.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenScal
import Definitions.hex_05.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqArithmeticGroupMulScalarOfMovedFramesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.L2.Theta Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.AllWt GlobalTheory.LevGeo GlobalTheory.LevPull GlobalTheory.FieldBC
open scoped ENNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.eq_arithmeticGroup_mul_scalar_of_moved_frames : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X₂ X : Data E r) (δ h : GL (Fin r) E), X₂.Ψ = X.Ψ → (∀ x ∈ X₂.dom, ∀ x' : Frame X.Ψ r, GlobalTheory.LevModel.Moved X₂ X δ x x' → ∃ γ ∈ X.Γ, ∃ b ∈ Bor X.Ψ r, lact h x' = rmul (lact γ x') b) → ∃ γ ∈ X.Γ, ∃ ζ : E, (h : Matrix (Fin r) (Fin r) E) = (γ : Matrix (Fin r) (Fin r) E) * Matrix.scalar (Fin r) ζ := by sorry
