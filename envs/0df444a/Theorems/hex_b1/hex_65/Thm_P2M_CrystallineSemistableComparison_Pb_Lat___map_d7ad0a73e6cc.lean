-- Prove2me | Theorems.hex_b1.hex_65.Thm_P2M_CrystallineSemistableComparison_Pb_Lat___map_d7ad0a73e6cc
-- name    : P2M_CrystallineSemistableComparison_Pb_Lat___map_d7ad0a73e6cc
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:53:48.126885+00:00
-- url     : https://prove2.me/theorems/b165d9bd-3c1a-4bd8-936e-9c175c166910
-- title:
--   P2 M Crystalline Semistable Comparison Pb Lat   map d7ad0a73e6cc: P2 M Crystalline Semistable Comparison Pb Lat   map d7ad0a73e6cc
-- statement:
--   The P2 M Crystalline Semistable Comparison Pb Lat   map d7ad0a73e6cc construction uses the P2 M Crystalline Semistable Comparison Pb Lat   map d7ad0a73e6cc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/LevelChainValuations/LatDefs.lean#L109-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/LevelChainValuations/LatDefs.lean#L109-L110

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
variable {W B W' B' : Type} [CommRing W] [CommRing B] [Algebra ℚ B] [CommRing W'] [CommRing B'] [Algebra ℚ B']
  (f : W →+* B) (ξ : W) (f' : W' →+* B') (ξ' : W') (l M : ℕ)

theorem P2M_CrystallineSemistableComparison_Pb_Lat___map_d7ad0a73e6cc (g : B →+* B') (h : ∀ x ∈ sub f ξ l M, g x ∈ sub f' ξ' l M) (x : A f ξ l M) :
    ι f' ξ' l M (map f ξ f' ξ' l M g h x) = g (ι f ξ l M x) := by sorry

alias «CrystallineSemistableComparison».«Pb».«Lat».«ι_map» := P2M_CrystallineSemistableComparison_Pb_Lat___map_d7ad0a73e6cc
