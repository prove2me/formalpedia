-- Prove2me | Theorems.hex_d1.hex_f2.Thm_GlobalTheory_finSigmaFinEquiv_lt_of_lex_lt
-- name    : GlobalTheory.finSigmaFinEquiv_lt_of_lex_lt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T06:49:51.852129+00:00
-- url     : https://prove2.me/theorems/d1f23051-3ffa-5aa4-887d-bb890cb3b0d4
-- title:
--   Global Theory: fin Sigma Fin Equiv lt of lex lt
-- statement:
--   The Global Theory construction uses the fin Sigma Fin Equiv lt of lex lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FinSigmaFinEquivSymmStrictMonoToLex.lean#L20-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FinSigmaFinEquivSymmStrictMonoToLex.lean#L20-L43

import Mathlib
import Definitions.hex_f2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSupportOfIsSubquotientProdIrr
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_d3.hex_12.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FinSigmaFinEquivSymmStrictMonoToLex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Matrix
open scoped TensorProduct
open GlobalTheory

theorem GlobalTheory.finSigmaFinEquiv_lt_of_lex_lt {s : ℕ} (t : Fin s → ℕ) (x y : (a : Fin s) × Fin (t a))
    (hxy : toLex x < toLex y) :
    (finSigmaFinEquiv x : Fin (∑ a, t a)) < finSigmaFinEquiv y := by sorry
