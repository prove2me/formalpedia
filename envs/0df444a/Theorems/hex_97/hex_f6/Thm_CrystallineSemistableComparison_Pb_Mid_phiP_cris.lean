-- Prove2me | Theorems.hex_97.hex_f6.Thm_CrystallineSemistableComparison_Pb_Mid_phiP_cris
-- name    : CrystallineSemistableComparison.Pb.Mid.phiP_cris
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T07:11:38.901844+00:00
-- url     : https://prove2.me/theorems/97f6e259-36e6-575d-b287-d40850d893e4
-- title:
--   Mid: phi P cris
-- statement:
--   The Mid construction uses the phi P cris property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/FrobeniusWittActions/TeichmullerCongruence.lean#L136-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/FrobeniusWittActions/TeichmullerCongruence.lean#L136-L139

import Mathlib
import Definitions.hex_6f.hex_d3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_IsUnitWitt
import Definitions.hex_d0.hex_44.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_MapAcrFromBase
import Definitions.hex_80.hex_8c.Def_P2M_SchFnPtTw_f300f6c82fe8
import Definitions.hex_48.hex_e5.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusWittActions_TeichmullerCongruence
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
open CategoryTheory Limits AlgebraicGeometry TensorProduct GroundTheory.PAdicHodge GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison.PAlg
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
open CrystallineSemistableComparison.Pb.Mid
variable (r : Res l K)
variable {r} {N : ℕ} (F : B.Fn (OK l K))

theorem CrystallineSemistableComparison.Pb.Mid.phiP_cris (n N : ℕ) (a : Acris l) : phiP l n N ((base l).cris n a) = (base l).cris n (phiA l N a) := by sorry
