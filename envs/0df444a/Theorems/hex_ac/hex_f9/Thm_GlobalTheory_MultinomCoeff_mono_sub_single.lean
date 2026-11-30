-- Prove2me | Theorems.hex_ac.hex_f9.Thm_GlobalTheory_MultinomCoeff_mono_sub_single
-- name    : GlobalTheory.MultinomCoeff.mono_sub_single
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T13:08:14.093989+00:00
-- url     : https://prove2.me/theorems/acf9765d-9aff-5b05-9d0b-bdd09fdeb987
-- title:
--   Multinom Coeff: mono sub single
-- statement:
--   The Multinom Coeff construction uses the mono sub single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffSumPowMulFactorial.lean#L14-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffSumPowMulFactorial.lean#L14-L20

import Mathlib
import Definitions.hex_b1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperFact
import Definitions.hex_88.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WinSet
import Definitions.hex_69.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffSumPowMulFactorial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.FlagPoly GlobalTheory.FlagForm GlobalTheory.FlagCurve Formalism.DegreeFormula
open GlobalTheory GlobalTheory.MultinomCoeff

theorem GlobalTheory.MultinomCoeff.mono_sub_single {σ : Type} [DecidableEq σ] (T : Finset σ) (s : σ) (hs : s ∈ T) :
    mono T - Finsupp.single s 1 = mono (T.erase s) := by sorry
