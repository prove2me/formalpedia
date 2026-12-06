-- Prove2me | Theorems.hex_97.hex_2f.Thm_P2M_CrystallineSemistableComparison_HT_H2_Hyp_lin__2f85c82f6d33
-- name    : P2M_CrystallineSemistableComparison_HT_H2_Hyp_lin__2f85c82f6d33
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T23:15:21.239612+00:00
-- url     : https://prove2.me/theorems/972fb9bf-23bb-502f-b14c-4622fb3679d5
-- title:
--   P2 M Crystalline Semistable Comparison HT H2 Hyp lin  2f85c82f6d33: P2 M Crystalline Semistable Comparison HT H2 Hyp lin  2f85c82f6d33
-- statement:
--   The P2 M Crystalline Semistable Comparison HT H2 Hyp lin  2f85c82f6d33 construction uses the P2 M Crystalline Semistable Comparison HT H2 Hyp lin  2f85c82f6d33 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/HodgeTateResidues/CompId.lean#L131-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/HodgeTateResidues/CompId.lean#L131-L135

import Mathlib
import Definitions.hex_09.hex_14.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_FirstChernHodgeTateCompatAlt
import Definitions.hex_14.hex_05.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_RedPullPd
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_da.hex_5f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_Same
import Definitions.hex_83.hex_e4.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_GammaIndependence_PullRId
import Definitions.hex_df.hex_a2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_CompId
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris DividedPowers
open CrystallineSemistableComparison CrystallineSemistableComparison.HT CrystallineSemistableComparison.HT.H2
open Pb
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} {Y : CB l K}
variable (S : ∀ m, Lv Y (m + 1))
variable {S}
open CrystallineSemistableComparison.HT.H2.Hyp
variable (H : Hyp S) {M : Model l K} (hM : M.Sm)
include H hM

theorem P2M_CrystallineSemistableComparison_HT_H2_Hyp_lin__2f85c82f6d33 {r j : ℕ} {x : Y.Fam M r j} (hx : CB.Comp x) (a : ℕ) (k : K) (φ : Module.Dual K (Hdg M.q a j)) :
    gam S x a (k • φ) = kC K k * gam S x a φ := by sorry

alias «CrystallineSemistableComparison».«HT».«H2».«Hyp».«lin'» := P2M_CrystallineSemistableComparison_HT_H2_Hyp_lin__2f85c82f6d33
