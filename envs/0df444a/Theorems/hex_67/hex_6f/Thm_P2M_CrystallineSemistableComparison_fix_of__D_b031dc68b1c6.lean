-- Prove2me | Theorems.hex_67.hex_6f.Thm_P2M_CrystallineSemistableComparison_fix_of__D_b031dc68b1c6
-- name    : P2M_CrystallineSemistableComparison_fix_of__D_b031dc68b1c6
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T01:29:40.634954+00:00
-- url     : https://prove2.me/theorems/676f237f-63e5-5249-9274-6d0026b8843d
-- title:
--   P2 M Crystalline Semistable Comparison fix of  D b031dc68b1c6: P2 M Crystalline Semistable Comparison fix of  D b031dc68b1c6
-- statement:
--   The P2 M Crystalline Semistable Comparison fix of  D b031dc68b1c6 construction uses the P2 M Crystalline Semistable Comparison fix of  D b031dc68b1c6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/TranscendentalPeriodUnits/CrystallineSemistableComparison.lean#L18-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/TranscendentalPeriodUnits/CrystallineSemistableComparison.lean#L18-L23

import Mathlib
import Definitions.hex_f5.hex_d3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_TranscendentalPeriodUnits_CrBase
import Definitions.hex_c0.hex_fa.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_TranscendentalPeriodUnits_CrystallineSemistableComparison
import Theorems.hex_87.hex_9b.Thm_GroundTheory_PAdicHodge_untilt_frobeniusEquiv_symm_epsilon_ne_one
import Theorems.hex_07.hex_7e.Thm_P2M_Formalism_BasicNotions_CmpTie_Compat__D_7a1f5880eda7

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
open Formalism.Per6 GroundTheory.PAdicHodge DeRhamPotentiallySemistable.DRPst
open CrystallineSemistableComparison
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
local notation "ιB" => ACris.iotaB (untilt_epsilon (p := l)) untilt_frobeniusEquiv_symm_epsilon_ne_one

theorem P2M_CrystallineSemistableComparison_fix_of__D_b031dc68b1c6 {x : BdR l} (h : ∀ g : K.fixingSubgroup, σD g.1 x = x) (σ : Gal(PadicAlgCl l/K)) : σ • x = x := by sorry

alias «CrystallineSemistableComparison».«fix_of_σD» := P2M_CrystallineSemistableComparison_fix_of__D_b031dc68b1c6
