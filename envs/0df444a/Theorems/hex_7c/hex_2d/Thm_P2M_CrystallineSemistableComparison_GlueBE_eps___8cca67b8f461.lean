-- Prove2me | Theorems.hex_7c.hex_2d.Thm_P2M_CrystallineSemistableComparison_GlueBE_eps___8cca67b8f461
-- name    : P2M_CrystallineSemistableComparison_GlueBE_eps___8cca67b8f461
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T14:57:51.765562+00:00
-- url     : https://prove2.me/theorems/7c2d27fd-60ae-5600-a19b-789ca6e3d494
-- title:
--   P2 M Crystalline Semistable Comparison Glue BE eps   8cca67b8f461: P2 M Crystalline Semistable Comparison Glue BE eps   8cca67b8f461
-- statement:
--   The P2 M Crystalline Semistable Comparison Glue BE eps   8cca67b8f461 construction uses the P2 M Crystalline Semistable Comparison Glue BE eps   8cca67b8f461 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/AtlasGroupActions/ExistsEpsPeriodTUnit.lean#L45-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/AtlasGroupActions/ExistsEpsPeriodTUnit.lean#L45-L47

import Mathlib
import Definitions.hex_a8.hex_0c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_BcrisRegularPeriodRing
import Definitions.hex_32.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_MapUSharp
import Definitions.hex_c6.hex_12.Def_GroundTheory_PAdicHodge_FontaineLemmaPeriod
import Definitions.hex_6c.hex_23.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AtlasGroupActions_ExistsEpsPeriodTUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory GroundTheory.PAdicHodge Formalism.Per6 DeRhamPotentiallySemistable.DRPst
open CrystallineSemistableComparison CrystallineSemistableComparison.GlueBE
variable (l : ℕ) [Fact l.Prime]

theorem P2M_CrystallineSemistableComparison_GlueBE_eps___8cca67b8f461 : (eps l).μ = algebraMap (AInf ℂ_[l] l) (ACris.ACris ℂ_[l] l) (AInf.mu (epsilon l)) := by sorry

alias «CrystallineSemistableComparison».«GlueBE».«eps_μ» := P2M_CrystallineSemistableComparison_GlueBE_eps___8cca67b8f461
