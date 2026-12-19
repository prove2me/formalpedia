-- Prove2me | Theorems.hex_8f.hex_e9.Thm_P2M_CrystallineSemistableComparison___uQ_f12d6d5f04f9
-- name    : P2M_CrystallineSemistableComparison___uQ_f12d6d5f04f9
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-19T00:20:23.936678+00:00
-- url     : https://prove2.me/theorems/8fe95971-949c-5d7f-899e-8bb27fe994a9
-- title:
--   P2 M Crystalline Semistable Comparison   u Q f12d6d5f04f9: P2 M Crystalline Semistable Comparison   u Q f12d6d5f04f9
-- statement:
--   The P2 M Crystalline Semistable Comparison   u Q f12d6d5f04f9 construction uses the P2 M Crystalline Semistable Comparison   u Q f12d6d5f04f9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/TranscendentalPeriodUnits/CharZeroBdR.lean#L26-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/TranscendentalPeriodUnits/CharZeroBdR.lean#L26-L26

import Mathlib
import Definitions.hex_c0.hex_fa.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_TranscendentalPeriodUnits_CrystallineSemistableComparison
import Definitions.hex_40.hex_29.Def_GroundTheory_PAdicHodge_WAFracB
import Definitions.hex_8d.hex_4b.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_TranscendentalPeriodUnits_CharZeroBdR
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

theorem P2M_CrystallineSemistableComparison___uQ_f12d6d5f04f9 (g : K.fixingSubgroup) : σD g.1 (uQ l) = uQ l + cK g := by sorry

alias «CrystallineSemistableComparison».«σ_uQ» := P2M_CrystallineSemistableComparison___uQ_f12d6d5f04f9
