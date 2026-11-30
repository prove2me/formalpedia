-- Prove2me | Theorems.hex_87.hex_e9.Thm_GlobalTheory_NormSign_card_sq
-- name    : GlobalTheory.NormSign.card_sq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:58:46.818479+00:00
-- url     : https://prove2.me/theorems/87e9caae-0f02-5fa5-ba4b-8ebfb1d025d7
-- title:
--   Norm Sign: card sq
-- statement:
--   The Norm Sign construction uses the card sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/QuadraticCharNegOne.lean#L69-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/QuadraticCharNegOne.lean#L69-L85

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_10.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_QuadraticCharNegOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators Pointwise
open Formalism.FrobeniusOrbits
open GlobalTheory GlobalTheory.NormSign

theorem GlobalTheory.NormSign.card_sq {l : ℕ} [Fact l.Prime] (hl : l % 4 = 3) {F : Type} [Field F] [Fintype F]
    (h2 : ringChar F ≠ 2) (hF : ringChar F ≠ l) {b : F} (hb : b ^ 2 = -(l : F)) :
    quadraticChar (ZMod l) (Fintype.card F) = 1 := by sorry
