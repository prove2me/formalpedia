-- Prove2me | Theorems.hex_af.hex_a3.Thm_CrystallineSemistableComparison_Pb_Lat_dpComap_dpow
-- name    : CrystallineSemistableComparison.Pb.Lat.dpComap_dpow
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:14:27.334801+00:00
-- url     : https://prove2.me/theorems/afa35bae-8ccc-47e6-aead-0645b4a2df96
-- title:
--   Lat: dp Comap dpow
-- statement:
--   The Lat construction uses the dp Comap dpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/LevelChainValuations/LatDefs.lean#L44-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/LevelChainValuations/LatDefs.lean#L44-L45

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
variable {A B : Type} [CommRing A] [CommRing B] (ι : A →+* B) {J : Ideal B} (δ : DividedPowers J)
variable {ι δ}

theorem CrystallineSemistableComparison.Pb.Lat.dpComap_dpow (hι : Function.Injective ι) (h : DPClosed ι δ) {n : ℕ} {x : A} (hx : ι x ∈ J) :
    ι ((dpComap hι h).dpow n x) = δ.dpow n (ι x) := by sorry
