-- Prove2me | Theorems.hex_6f.hex_af.Thm_GlobalTheory_T_frameSection_slice_eq_poly_div_det_pow
-- name    : GlobalTheory.T.frameSection_slice_eq_poly_div_det_pow
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-25T12:38:21.592193+00:00
-- url     : https://prove2.me/theorems/6faf30f1-db71-5ce4-ba8e-709d3e86ffd8
-- title:
--   T: frame Section slice eq poly div det pow
-- statement:
--   The T construction uses the frame Section slice eq poly div det pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrameSectionSliceEqPolyDivDetPowStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrameSectionSliceEqPolyDivDetPowStatement.lean#L8-L9

import Mathlib
import Definitions.hex_84.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameSectionSliceEqPolyDivDetPow
import Mathlib
import Definitions.hex_b0.hex_49.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_Signature
import Definitions.hex_e8.hex_76.Def_ReciprocityTheory_SemistableReduction_LatAll
import Definitions.hex_2a.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameSectionSliceEqPolyDivDetPowStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.frameSection_slice_eq_poly_div_det_pow : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r) [DecidableEq X.Ψ], (∀ x : Frame X.Ψ r, x ∈ X.dom ↔ ∀ τ, (mat x τ).det ≠ 0) → ∀ (la : Wt X.Ψ r) (N : ℕ), (∀ τ i, 0 ≤ la τ i + N) → ∀ P : Frame X.Ψ r → ℂ, X.IsSec la P → ∀ x ∈ X.dom, ∀ τ : X.Ψ, ∃ F : MvPolynomial (Fin r × Fin r) ℂ, F.IsHomogeneous (∑ i, (la τ i + N).toNat) ∧ ∀ y : Fin r → Fin r → ℂ, (Matrix.of y).det ≠ 0 → P (Function.update x τ y) = MvPolynomial.eval (fun ij => y ij.1 ij.2) F * ((Matrix.of y).det)⁻¹ ^ N := by sorry
