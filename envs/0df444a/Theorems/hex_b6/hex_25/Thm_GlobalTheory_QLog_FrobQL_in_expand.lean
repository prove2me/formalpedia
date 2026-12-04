-- Prove2me | Theorems.hex_b6.hex_25.Thm_GlobalTheory_QLog_FrobQL_in_expand
-- name    : GlobalTheory.QLog.FrobQL.in_expand
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T06:52:22.059642+00:00
-- url     : https://prove2.me/theorems/b62543d8-3148-5a90-b3f5-504ab89adfed
-- title:
--   Frob QL: in expand
-- statement:
--   The Frob QL construction uses the in expand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuasiLogLiftPdivGroupFrame.lean#L34-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuasiLogLiftPdivGroupFrame.lean#L34-L43

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_cc.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubstSubInStatement
import Definitions.hex_19.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedInOfQuasiLogarithmStatement
import Definitions.hex_17.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiLogLiftPdivGroupFrame
import Theorems.hex_49.hex_75.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_expand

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
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
open GlobalTheory GlobalTheory.QLog GlobalTheory.QLog.FrobQL
variable {B Q : Type} [CommRing B] [CommRing Q] [Algebra B Q]

theorem GlobalTheory.QLog.FrobQL.in_expand {σ : Type} (p : ℕ) (hp : p ≠ 0) {N : Ideal B} {f : MvPowerSeries σ Q}
    (hf : In N f) : In N (expand p hp f) := by sorry
