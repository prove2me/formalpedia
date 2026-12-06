-- Prove2me | Theorems.hex_52.hex_6c.Thm_PositivityTheory_LocInh_frob_root_eq
-- name    : PositivityTheory.LocInh.frob_root_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:50:44.551008+00:00
-- url     : https://prove2.me/theorems/526c8ff2-ba2b-53b8-98ef-500dff7664a5
-- title:
--   Loc Inh: frob root eq
-- statement:
--   The Loc Inh construction uses the frob root eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/FrobAinfMapFrobenius.lean#L12-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/FrobAinfMapFrobenius.lean#L12-L22

import Mathlib
import Definitions.hex_e6.hex_43.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_ExistsMapEqOfPowMul
import Definitions.hex_77.hex_ce.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_FrobAinfMapFrobenius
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

theorem PositivityTheory.LocInh.frob_root_eq {F : Type} [Field F] {a b : F} {m n : ℕ} (hm : 0 < m) (hc : m.Coprime n)
    (ha : a ^ m = 1) (hb : b ^ m = 1) (h : a ^ n = b ^ n) : a = b := by sorry
