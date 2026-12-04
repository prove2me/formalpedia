-- Prove2me | Theorems.hex_cc.hex_83.Thm_GlobalTheory_WachPlace_colL_mul_eq
-- name    : GlobalTheory.WachPlace.colL_mul_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T13:57:51.894434+00:00
-- url     : https://prove2.me/theorems/cc8347b6-85f6-50a6-a563-33ec9f4ed6cb
-- title:
--   Wach Place: col L mul eq
-- statement:
--   The Wach Place construction uses the col L mul eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMulVecEqPow.lean#L51-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMulVecEqPow.lean#L51-L53

import Mathlib
import Definitions.hex_a7.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankOfMulEqOne
import Definitions.hex_97.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMulVecEqPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open PowerSeries Formalism.CohomologicalDescent Formalism.CohomologicalDescent.HeightDescentMinors Formalism.CohomologicalDescent.FrobeniusPeriodChange
open GlobalTheory GlobalTheory.WachPlace
variable {F : Type} [Field F] {a b c : ℕ}

theorem GlobalTheory.WachPlace.colL_mul_eq (A : Mx F⟦X⟧ a b) {B : Mx F⟦X⟧ b c} (h : lrank B = b) : colL (A * B) = colL A := by sorry
