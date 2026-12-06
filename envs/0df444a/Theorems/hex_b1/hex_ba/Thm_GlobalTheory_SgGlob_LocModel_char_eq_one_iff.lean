-- Prove2me | Theorems.hex_b1.hex_ba.Thm_GlobalTheory_SgGlob_LocModel_char_eq_one_iff
-- name    : GlobalTheory.SgGlob.LocModel.char_eq_one_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T10:52:40.911666+00:00
-- url     : https://prove2.me/theorems/b1ba04f6-0a0c-5626-80aa-bab107e41596
-- title:
--   Loc Model: char eq one iff
-- statement:
--   The Loc Model construction uses the char eq one iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/ExistsHaarSplit.lean#L331-L356
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/ExistsHaarSplit.lean#L331-L356

import Mathlib
import Definitions.hex_6e.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PsiEDef
import Definitions.hex_b0.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsContinuousPadic
import Definitions.hex_26.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIrreducible
import Definitions.hex_03.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NegOneNormFromCmFieldFiniteAdeles
import Definitions.hex_e8.hex_21.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsHaarSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel IsDedekindDomain NumberField Formalism.MainNotions.S.Loc MeasureTheory
open GlobalTheory GlobalTheory.SgGlob GlobalTheory.SgGlob.LocModel

theorem GlobalTheory.SgGlob.LocModel.char_eq_one_iff (l : ℕ) [hl : Fact l.Prime] (x : ℚ_[l]) (z : ℂ)
    (h : ∃ a : ℚ, (∃ n : ℕ, a.den = l ^ n) ∧ ‖x - (a : ℚ_[l])‖ ≤ 1 ∧
      z = Complex.exp (2 * Real.pi * Complex.I * (a : ℂ))) : z = 1 ↔ ‖x‖ ≤ 1 := by sorry
