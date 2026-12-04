-- Prove2me | Theorems.hex_b6.hex_db.Thm_GlobalTheory_LFCompare_char_eq_one
-- name    : GlobalTheory.LFCompare.char_eq_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T03:21:36.502504+00:00
-- url     : https://prove2.me/theorems/b6dbd15d-cd45-5138-8e37-edf9df2a49ab
-- title:
--   LFCompare: char eq one
-- statement:
--   The LFCompare construction uses the char eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/EqZeroOfMul.lean#L149-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/EqZeroOfMul.lean#L149-L181

import Mathlib
import Definitions.hex_65.hex_22.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClassPinsRec
import Definitions.hex_24.hex_84.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_CoefficientSpaceWeights
import Definitions.hex_5b.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ThetaLetterEquivConjugate
import Definitions.hex_78.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_GeneralLinearGroupCharEqOneOfDetEqOne
import Definitions.hex_65.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FiniteNotIsUnitOneAddSmul
import Definitions.hex_8d.hex_53.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_EqZeroOfMul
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
open GlobalTheory GlobalTheory.LFCompare
open Polynomial

theorem GlobalTheory.LFCompare.char_eq_one {F A n : Type} [Field F] [CharZero F] [CommGroup A] [Fintype n] [DecidableEq n]
    (ψ : GL n F →* A) (g : GL n F) (hg : (g : Matrix n n F).det = 1) : ψ g = 1 := by sorry
