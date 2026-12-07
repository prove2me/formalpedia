-- Prove2me | Theorems.hex_cb.hex_a0.Thm_P2M_PositivityTheory_LocInh__CD_qB_8faee73605a6
-- name    : P2M_PositivityTheory_LocInh__CD_qB_8faee73605a6
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T00:39:18.788981+00:00
-- url     : https://prove2.me/theorems/cba06fd9-7cd3-5e29-9fb1-558283dd9387
-- title:
--   P2 M Positivity Theory Loc Inh  CD q B 8faee73605a6: P2 M Positivity Theory Loc Inh  CD q B 8faee73605a6
-- statement:
--   The P2 M Positivity Theory Loc Inh  CD q B 8faee73605a6 construction uses the P2 M Positivity Theory Loc Inh  CD q B 8faee73605a6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/ExistsMapEqOfPowMul.lean#L235-L236
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/ExistsMapEqOfPowMul.lean#L235-L236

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

theorem P2M_PositivityTheory_LocInh__CD_qB_8faee73605a6 (q : ℚ_[l]) : ιCD l (qB l q) = oD l (algebraMap ℚ_[l] (Om l) q) := by sorry

alias «PositivityTheory».«LocInh».«ιCD_qB» := P2M_PositivityTheory_LocInh__CD_qB_8faee73605a6
