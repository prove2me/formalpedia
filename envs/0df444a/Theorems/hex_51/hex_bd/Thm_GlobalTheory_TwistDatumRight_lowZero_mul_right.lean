-- Prove2me | Theorems.hex_51.hex_bd.Thm_GlobalTheory_TwistDatumRight_lowZero_mul_right
-- name    : GlobalTheory.TwistDatumRight.lowZero_mul_right
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:11:35.939134+00:00
-- url     : https://prove2.me/theorems/51bd78f2-7694-57cd-8f1e-19ddfdc336c4
-- title:
--   Twist Datum Right: low Zero mul right
-- statement:
--   The Twist Datum Right construction uses the low Zero mul right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LowZeroMulRightIff.lean#L19-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LowZeroMulRightIff.lean#L19-L23

import Mathlib
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_1b.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LowZeroMulRightIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.BasicNotions Formalism.L2.DIV Formalism.IndefR.Datum
open scoped Matrix
open GlobalTheory GlobalTheory.TwistDatumRight
variable {κ : Type} [CommRing κ] {b r : ℕ}

theorem GlobalTheory.TwistDatumRight.lowZero_mul_right {y : Matrix (Fin b) (Fin r) κ} (hy : LowZero r y) (h : Matrix (Fin r) (Fin r) κ) :
    LowZero r (y * h) := by sorry
