-- Prove2me | Theorems.hex_93.hex_f7.Thm_P2M_CrystallineSemistableComparison_GlueP__cup_ex_e674c921fe8c
-- name    : P2M_CrystallineSemistableComparison_GlueP__cup_ex_e674c921fe8c
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-19T00:32:37.619295+00:00
-- url     : https://prove2.me/theorems/93f7ed9e-7fc7-589c-a585-8abd6a94adca
-- title:
--   P2 M Crystalline Semistable Comparison Glue P  cup ex e674c921fe8c: P2 M Crystalline Semistable Comparison Glue P  cup ex e674c921fe8c
-- statement:
--   The P2 M Crystalline Semistable Comparison Glue P  cup ex e674c921fe8c construction uses the P2 M Crystalline Semistable Comparison Glue P  cup ex e674c921fe8c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/LimitBilinearCup/LimOneExAlt.lean#L44-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/LimitBilinearCup/LimOneExAlt.lean#L44-L47

import Mathlib
import Definitions.hex_0d.hex_bf.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_EtMapP
import Definitions.hex_d6.hex_8b.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_LimitBilinearCup_PairingFirstChernValue
import Definitions.hex_74.hex_c3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_LimitBilinearCup_LimOneEx
import Definitions.hex_9f.hex_be.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AtlasGroupActions_FirstChernCompatGlue
import Definitions.hex_ec.hex_c1.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AtlasGroupActions_FirstChernClassUnique
import Definitions.hex_cd.hex_d1.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AtlasGroupActions_EtaleMapFirstChern
import Definitions.hex_0c.hex_f3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_TranscendentalPeriodUnits_IsUOfIsUnit
import Definitions.hex_df.hex_8a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_LimitBilinearCup_LimOneExAlt
import Theorems.hex_79.hex_21.Thm_CrystallineSemistableComparison_AdicCoh_cup_ex
import Theorems.hex_56.hex_30.Thm_CrystallineSemistableComparison_GlueLim_cup_ex
import Theorems.hex_41.hex_a1.Thm_P2M_CrystallineSemistableComparison_GlueL__cup_ex_18760caccdef

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TensorProduct
open GroundTheory.PAdicHodge
open CrystallineSemistableComparison
open CrystallineSemistableComparison.GlueP'
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}

theorem P2M_CrystallineSemistableComparison_GlueP__cup_ex_e674c921fe8c (hC : B.CompatH l) (M : Model l K) {i j : ℕ} (x : (M.HA true).N i) (y : (M.HA true).N j) :
    ∃ z, (M.HA true).cup x y z := by sorry

alias «CrystallineSemistableComparison».«GlueP'».«cup_ex» := P2M_CrystallineSemistableComparison_GlueP__cup_ex_e674c921fe8c
