-- Prove2me | Theorems.hex_79.hex_b1.Thm_P2M_PositivityTheory_LocInh__CD_uB_4220527536fc
-- name    : P2M_PositivityTheory_LocInh__CD_uB_4220527536fc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T00:39:01.845089+00:00
-- url     : https://prove2.me/theorems/79b11040-f551-5c4d-9cab-ef5a0b3cbe8b
-- title:
--   P2 M Positivity Theory Loc Inh  CD u B 4220527536fc: P2 M Positivity Theory Loc Inh  CD u B 4220527536fc
-- statement:
--   The P2 M Positivity Theory Loc Inh  CD u B 4220527536fc construction uses the P2 M Positivity Theory Loc Inh  CD u B 4220527536fc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/ExistsMapEqOfPowMul.lean#L229-L230
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/ExistsMapEqOfPowMul.lean#L229-L230

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_09.hex_f1.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_InstCommRingBcris
import Definitions.hex_f6.hex_b9.Def_GroundTheory_PAdicHodge_BCrisPlusInvariants
import Definitions.hex_e6.hex_43.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_ExistsMapEqOfPowMul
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
variable (l : ℕ) [Fact l.Prime]
local notation "Acris" => ACris.ACris ℂ_[l] l
variable {l}

theorem P2M_PositivityTheory_LocInh__CD_uB_4220527536fc (c : ↥(MaximalUnramifiedExtension l)) : ιCD l (uB l c) = oD l (c : Om l) := by sorry

alias «PositivityTheory».«LocInh».«ιCD_uB» := P2M_PositivityTheory_LocInh__CD_uB_4220527536fc
