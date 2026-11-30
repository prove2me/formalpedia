-- Prove2me | Theorems.hex_8f.hex_58.Thm_GlobalTheory_QNorm_mem_normSub_of_isSquare
-- name    : GlobalTheory.QNorm.mem_normSub_of_isSquare
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-24T16:24:41.112211+00:00
-- url     : https://prove2.me/theorems/8f58b257-be89-4cd2-a103-0924f3901c37
-- title:
--   QNorm: mem norm Sub of is Square
-- statement:
--   The QNorm construction uses the mem norm Sub of is Square property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/IsSquareOfSUnitLocalSquareFiniteRealPlaces.lean#L10-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/IsSquareOfSUnitLocalSquareFiniteRealPlaces.lean#L10-L25

import Mathlib
import Definitions.hex_e1.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_SqSubLeNormSub
import Definitions.hex_ee.hex_64.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SUnitsSupUnitsLocalNormsSqrtNeTopStatement
import Definitions.hex_a6.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsSquareOfSUnitLocalSquareFiniteRealPlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.QNorm
open scoped WithZero
open GlobalTheory GlobalTheory.QNorm

theorem GlobalTheory.QNorm.mem_normSub_of_isSquare {F L : Type} [Field F] [CharZero F] [Field L] (φ : F →+* L)
    (δ : Fˣ) (h : IsSquare (φ (δ : F))) (x : Fˣ) : x ∈ normSub φ (δ : F) := by sorry
