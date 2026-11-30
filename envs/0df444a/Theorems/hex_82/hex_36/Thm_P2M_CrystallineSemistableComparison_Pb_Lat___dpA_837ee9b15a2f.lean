-- Prove2me | Theorems.hex_82.hex_36.Thm_P2M_CrystallineSemistableComparison_Pb_Lat___dpA_837ee9b15a2f
-- name    : P2M_CrystallineSemistableComparison_Pb_Lat___dpA_837ee9b15a2f
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:53:44.705253+00:00
-- url     : https://prove2.me/theorems/8236c04f-cf27-4c0c-9b99-a159809bbec8
-- title:
--   P2 M Crystalline Semistable Comparison Pb Lat   dp A 837ee9b15a2f: P2 M Crystalline Semistable Comparison Pb Lat   dp A 837ee9b15a2f
-- statement:
--   The P2 M Crystalline Semistable Comparison Pb Lat   dp A 837ee9b15a2f construction uses the P2 M Crystalline Semistable Comparison Pb Lat   dp A 837ee9b15a2f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/LevelChainValuations/LatDefs.lean#L74-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/LevelChainValuations/LatDefs.lean#L74-L74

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

theorem P2M_CrystallineSemistableComparison_Pb_Lat___dpA_837ee9b15a2f (i : ℕ) : ι f ξ l M (dpA f ξ l M i) = dpE f ξ l M i := by sorry

alias «CrystallineSemistableComparison».«Pb».«Lat».«ι_dpA» := P2M_CrystallineSemistableComparison_Pb_Lat___dpA_837ee9b15a2f
