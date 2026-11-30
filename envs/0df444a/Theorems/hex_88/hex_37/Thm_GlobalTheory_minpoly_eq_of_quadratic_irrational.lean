-- Prove2me | Theorems.hex_88.hex_37.Thm_GlobalTheory_minpoly_eq_of_quadratic_irrational
-- name    : GlobalTheory.minpoly_eq_of_quadratic_irrational
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:33:54.824461+00:00
-- url     : https://prove2.me/theorems/883738d1-fe1f-4c8e-9c9b-eb1dcbd92711
-- title:
--   Global Theory: minpoly eq of quadratic irrational
-- statement:
--   The Global Theory construction uses the minpoly eq of quadratic irrational property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/QuadraticFieldDiscPrimeThreeModFour.lean#L21-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/QuadraticFieldDiscPrimeThreeModFour.lean#L21-L28

import Mathlib
import Definitions.hex_e1.hex_24.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsIsKroneckerCharOfDiscr
import Definitions.hex_7a.hex_85.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_QuadraticFieldDiscPrimeThreeModFour
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IntermediateField Polynomial
open GlobalTheory
open NumberField IntermediateField Polynomial

theorem GlobalTheory.minpoly_eq_of_quadratic_irrational {K : Type*} [Field K] [Algebra ℚ K]
    (p : ℚ[X]) (hm : p.Monic) (hd : p.natDegree = 2) (x : K) (hx : aeval x p = 0)
    (hr : x ∉ (algebraMap ℚ K).range) : p = minpoly ℚ x := by sorry
