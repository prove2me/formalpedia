-- Prove2me | Theorems.hex_98.hex_24.Thm_PositivityTheory_LocInh_fund_read
-- name    : PositivityTheory.LocInh.fund_read
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:58:16.602778+00:00
-- url     : https://prove2.me/theorems/98244665-6d43-5585-b6b6-0bf4c02777eb
-- title:
--   Loc Inh: fund read
-- statement:
--   The Loc Inh construction uses the fund read property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/FundIotaTANeZero.lean#L24-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/FundIotaTANeZero.lean#L24-L32

import Mathlib
import Definitions.hex_e6.hex_43.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_ExistsMapEqOfPowMul
import Definitions.hex_77.hex_ce.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_FrobAinfMapFrobenius
import Definitions.hex_49.hex_3c.Def_GroundTheory_PAdicHodge_FundamentalSeqFixed
import Definitions.hex_3f.hex_f7.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_FundIotaTANeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.LocInh
open GroundTheory.PAdicHodge Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc

theorem PositivityTheory.LocInh.fund_read {A B R E : Type} [CommRing A] [CommRing B] [CommRing R] [Field E]
    {f : A →+* B} {ι : B →+* E} {c : A →+* E} (hc : Fac ι f c) {i : A →+* R} {j : R →+* E}
    (hj : Function.Injective j) (e : ∀ x, c x = j (i x)) {a t y : A} {b : B} {z : R}
    (hz : ι b = j z) {m n : ℕ} (h : f a ^ m * f t ^ n * b = f y) :
    i y = i a ^ m * i t ^ n * z := by sorry
