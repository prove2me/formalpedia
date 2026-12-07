-- Prove2me | Theorems.hex_69.hex_57.Thm_P2M_PositivityTheory_LocInh__B_cB_f1900dbe845a
-- name    : P2M_PositivityTheory_LocInh__B_cB_f1900dbe845a
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T00:39:33.41148+00:00
-- url     : https://prove2.me/theorems/6957d72e-d9cf-57d0-8150-ca450246de1f
-- title:
--   P2 M Positivity Theory Loc Inh  B c B f1900dbe845a: P2 M Positivity Theory Loc Inh  B c B f1900dbe845a
-- statement:
--   The P2 M Positivity Theory Loc Inh  B c B f1900dbe845a construction uses the P2 M Positivity Theory Loc Inh  B c B f1900dbe845a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/ExistsMapEqOfPowMul.lean#L179-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/ExistsMapEqOfPowMul.lean#L179-L181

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

theorem P2M_PositivityTheory_LocInh__B_cB_f1900dbe845a (x : Acris) : Per6.φB l (Per6.cB l x) = Per6.cB l (ACris.phi ℂ_[l] l x) := by sorry

alias «PositivityTheory».«LocInh».«φB_cB» := P2M_PositivityTheory_LocInh__B_cB_f1900dbe845a
