-- Prove2me | Theorems.hex_9a.hex_0c.Thm_P2M_PositivityTheory_LocInh__B_comp_d33a606b75c9
-- name    : P2M_PositivityTheory_LocInh__B_comp_d33a606b75c9
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:17:15.714484+00:00
-- url     : https://prove2.me/theorems/9a0c22e9-425b-59e6-94ac-7c1221447992
-- title:
--   P2 M Positivity Theory Loc Inh  B comp d33a606b75c9: P2 M Positivity Theory Loc Inh  B comp d33a606b75c9
-- statement:
--   The P2 M Positivity Theory Loc Inh  B comp d33a606b75c9 construction uses the P2 M Positivity Theory Loc Inh  B comp d33a606b75c9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/ExistsMapEqOfPowMul.lean#L184-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/ExistsMapEqOfPowMul.lean#L184-L186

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

theorem P2M_PositivityTheory_LocInh__B_comp_d33a606b75c9 (g : GQ l) :
    (Per6.σB g).comp (Per6.cB l) = (Per6.cB l).comp (ACris.galCris (Per6.toBot g)) := by sorry

alias «PositivityTheory».«LocInh».«σB_comp» := P2M_PositivityTheory_LocInh__B_comp_d33a606b75c9
