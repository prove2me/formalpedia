-- Prove2me | Theorems.hex_63.hex_f2.Thm_GlobalTheory_SigCong_card_pos_le_of_conj
-- name    : GlobalTheory.SigCong.card_pos_le_of_conj
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T23:51:19.101662+00:00
-- url     : https://prove2.me/theorems/63f23592-83bd-50d2-b0fc-554c23d7472e
-- title:
--   Sig Cong: card pos le of conj
-- statement:
--   The Sig Cong construction uses the card pos le of conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SylvesterInertiaInvariance.lean#L9-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SylvesterInertiaInvariance.lean#L9-L31

import Mathlib
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_85.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HopfOrderScalarExtension
import Definitions.hex_f8.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SylvesterInertiaInvariance
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.SigCong

theorem GlobalTheory.SigCong.card_pos_le_of_conj {n : ℕ} (A B X : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
    (hB : B.IsHermitian) (hX : Xᴴ * A * X = B) :
    Fintype.card {i : Fin n // 0 < hB.eigenvalues i} ≤ Fintype.card {i : Fin n // 0 < hA.eigenvalues i} := by sorry
