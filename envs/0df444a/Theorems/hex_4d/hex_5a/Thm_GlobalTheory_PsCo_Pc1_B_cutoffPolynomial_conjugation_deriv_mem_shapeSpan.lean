-- Prove2me | Theorems.hex_4d.hex_5a.Thm_GlobalTheory_PsCo_Pc1_B_cutoffPolynomial_conjugation_deriv_mem_shapeSpan
-- name    : GlobalTheory.PsCo.Pc1.B.cutoffPolynomial_conjugation_deriv_mem_shapeSpan
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T14:19:18.725449+00:00
-- url     : https://prove2.me/theorems/4d5aa5e6-546f-5a17-8c23-2386f6f1e597
-- title:
--   B: cutoff Polynomial conjugation deriv mem shape Span
-- statement:
--   The B construction uses the cutoff Polynomial conjugation deriv mem shape Span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CutoffPolynomialConjugationDerivMemShapeSpan.lean#L132-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CutoffPolynomialConjugationDerivMemShapeSpan.lean#L132-L166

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

theorem GlobalTheory.PsCo.Pc1.B.cutoffPolynomial_conjugation_deriv_mem_shapeSpan : StBasDeriv := by sorry
