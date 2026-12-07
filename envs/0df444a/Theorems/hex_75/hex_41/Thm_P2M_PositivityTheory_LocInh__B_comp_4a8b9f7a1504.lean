-- Prove2me | Theorems.hex_75.hex_41.Thm_P2M_PositivityTheory_LocInh__B_comp_4a8b9f7a1504
-- name    : P2M_PositivityTheory_LocInh__B_comp_4a8b9f7a1504
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:22:46.296518+00:00
-- url     : https://prove2.me/theorems/7541bb79-8376-5ed9-8506-a7faa472a3a9
-- title:
--   P2 M Positivity Theory Loc Inh  B comp 4a8b9f7a1504: P2 M Positivity Theory Loc Inh  B comp 4a8b9f7a1504
-- statement:
--   The P2 M Positivity Theory Loc Inh  B comp 4a8b9f7a1504 construction uses the P2 M Positivity Theory Loc Inh  B comp 4a8b9f7a1504 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/ExistsMapEqOfPowMul.lean#L175-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/ExistsMapEqOfPowMul.lean#L175-L176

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

theorem P2M_PositivityTheory_LocInh__B_comp_4a8b9f7a1504 : (Per6.φB l).comp (Per6.cB l) = (Per6.cB l).comp (ACris.phi ℂ_[l] l) := by sorry

alias «PositivityTheory».«LocInh».«φB_comp» := P2M_PositivityTheory_LocInh__B_comp_4a8b9f7a1504
