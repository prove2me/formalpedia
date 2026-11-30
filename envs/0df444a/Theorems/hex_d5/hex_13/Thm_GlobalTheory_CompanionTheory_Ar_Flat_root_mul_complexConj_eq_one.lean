-- Prove2me | Theorems.hex_d5.hex_13.Thm_GlobalTheory_CompanionTheory_Ar_Flat_root_mul_complexConj_eq_one
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.root_mul_complexConj_eq_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T09:56:06.242524+00:00
-- url     : https://prove2.me/theorems/d5131ecb-043f-4434-a8fd-11a0b6006855
-- title:
--   Flat: root mul complex Conj eq one
-- statement:
--   The Flat construction uses the root mul complex Conj eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/RootMulComplexConjEqOne.lean#L7-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/RootMulComplexConjEqOne.lean#L7-L16

import Mathlib
import Definitions.hex_5f.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ZarhinBundleKernelSecondCoordEquations
import Definitions.hex_05.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_RootMulComplexConjEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat

theorem GlobalTheory.CompanionTheory.Ar.Flat.root_mul_complexConj_eq_one {E : Type} [Field E] [NumberField E] [IsCMField E]
    (x : E) (n : ℕ) (hn : 0 < n) (hx : x ^ n = 1) : x * IsCMField.complexConj E x = 1 := by sorry
