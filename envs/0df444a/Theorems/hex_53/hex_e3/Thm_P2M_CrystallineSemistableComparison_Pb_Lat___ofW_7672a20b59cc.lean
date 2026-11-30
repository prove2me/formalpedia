-- Prove2me | Theorems.hex_53.hex_e3.Thm_P2M_CrystallineSemistableComparison_Pb_Lat___ofW_7672a20b59cc
-- name    : P2M_CrystallineSemistableComparison_Pb_Lat___ofW_7672a20b59cc
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:53:47.055651+00:00
-- url     : https://prove2.me/theorems/53e38465-2c7d-4a62-a0dc-5156aec82d5e
-- title:
--   P2 M Crystalline Semistable Comparison Pb Lat   of W 7672a20b59cc: P2 M Crystalline Semistable Comparison Pb Lat   of W 7672a20b59cc
-- statement:
--   The P2 M Crystalline Semistable Comparison Pb Lat   of W 7672a20b59cc construction uses the P2 M Crystalline Semistable Comparison Pb Lat   of W 7672a20b59cc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/LevelChainValuations/LatDefs.lean#L70-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/LevelChainValuations/LatDefs.lean#L70-L70

import Mathlib
import Definitions.hex_d4.hex_f1.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Lat
variable {W B : Type} [CommRing W] [CommRing B] [Algebra ℚ B] (f : W →+* B) (ξ : W) (l M : ℕ)

theorem P2M_CrystallineSemistableComparison_Pb_Lat___ofW_7672a20b59cc (w : W) : ι f ξ l M (ofW f ξ l M w) = f w := by sorry

alias «CrystallineSemistableComparison».«Pb».«Lat».«ι_ofW» := P2M_CrystallineSemistableComparison_Pb_Lat___ofW_7672a20b59cc
