-- Prove2me | Theorems.hex_d4.hex_c0.Thm_GlobalTheory_T_conj_skew_mem_productSpecialUnitaryLieAlgebra
-- name    : GlobalTheory.T.conj_skew_mem_productSpecialUnitaryLieAlgebra
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:27:09.827921+00:00
-- url     : https://prove2.me/theorems/d4c0efa6-a36b-47ca-99cf-320b9b8ed7a9
-- title:
--   T: conj skew mem product Special Unitary Lie Algebra
-- statement:
--   The T construction uses the conj skew mem product Special Unitary Lie Algebra property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjSkewMemProductSpecialUnitaryLieAlgebraStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjSkewMemProductSpecialUnitaryLieAlgebraStatement.lean#L8-L9

import Mathlib
import Definitions.hex_39.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjSkewMemProductSpecialUnitaryLieAlgebra
import Mathlib
import Definitions.hex_2c.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemDomOfOrth
import Definitions.hex_ad.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjSkewMemProductSpecialUnitaryLieAlgebraStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates GlobalTheory.SUVol GlobalTheory.RiemConst GlobalTheory.SUChartSection
open scoped ComplexConjugate ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.conj_skew_mem_productSpecialUnitaryLieAlgebra : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r) {x : Frame X.Ψ r}, IsOrth X x → ∀ (Y : X.Ψ → Matrix (Fin r) (Fin r) ℂ), (∀ τ a b, Y τ b a * ((sgn X.p0 (b : ℕ) : ℝ) : ℂ) + ((sgn X.p0 (a : ℕ) : ℝ) : ℂ) * conj (Y τ a b) = 0) → (∀ τ a, Y τ a a = 0) → (fun τ => ((mat x τ * Y τ * (mat x τ)⁻¹ : Matrix (Fin r) (Fin r) ℂ) : Fin r → Fin r → ℂ)) ∈ realLie X.Ψ X.Gm := by sorry
