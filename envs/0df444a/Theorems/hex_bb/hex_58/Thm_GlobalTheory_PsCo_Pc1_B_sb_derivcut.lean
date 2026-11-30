-- Prove2me | Theorems.hex_bb.hex_58.Thm_GlobalTheory_PsCo_Pc1_B_sb_derivcut
-- name    : GlobalTheory.PsCo.Pc1.B.sb_derivcut
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T14:16:52.829748+00:00
-- url     : https://prove2.me/theorems/bb580e69-74ce-4f5b-887e-b7c84979ce54
-- title:
--   B: sb derivcut
-- statement:
--   The B construction uses the sb derivcut property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CutoffPolynomialConjugationDerivMemShapeSpan.lean#L11-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CutoffPolynomialConjugationDerivMemShapeSpan.lean#L11-L18

import Mathlib
import Definitions.hex_d9.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TCoefMInMMul
import Definitions.hex_bb.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CutoffPolynomialConjugationDerivMemShapeSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
open scoped ContDiff
open GlobalTheory.PsCo.Pc1
noncomputable section
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.Pc1 GlobalTheory.PsCo.Pc1.B

theorem GlobalTheory.PsCo.Pc1.B.sb_derivcut (H : ℝ → ℝ) (hH : IsCutFn H) : IsCutFn (deriv H) := by sorry
