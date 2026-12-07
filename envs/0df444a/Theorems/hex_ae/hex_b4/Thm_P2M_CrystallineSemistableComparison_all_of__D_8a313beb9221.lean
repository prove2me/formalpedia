-- Prove2me | Theorems.hex_ae.hex_b4.Thm_P2M_CrystallineSemistableComparison_all_of__D_8a313beb9221
-- name    : P2M_CrystallineSemistableComparison_all_of__D_8a313beb9221
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T01:31:34.159585+00:00
-- url     : https://prove2.me/theorems/aeb4e803-3fd8-50f8-bba7-0c0e97865b80
-- title:
--   P2 M Crystalline Semistable Comparison all of  D 8a313beb9221: P2 M Crystalline Semistable Comparison all of  D 8a313beb9221
-- statement:
--   The P2 M Crystalline Semistable Comparison all of  D 8a313beb9221 construction uses the P2 M Crystalline Semistable Comparison all of  D 8a313beb9221 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/TranscendentalPeriodUnits/CrystallineSemistableComparison.lean#L39-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/TranscendentalPeriodUnits/CrystallineSemistableComparison.lean#L39-L45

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

theorem P2M_CrystallineSemistableComparison_all_of__D_8a313beb9221 {P : BdR l → Prop} {x : BdR l} (h : ∀ g : K.fixingSubgroup, P (σD g.1 x))
    (σ : Gal(PadicAlgCl l/K)) : P (σ • x) := by sorry

alias «CrystallineSemistableComparison».«all_of_σD» := P2M_CrystallineSemistableComparison_all_of__D_8a313beb9221
