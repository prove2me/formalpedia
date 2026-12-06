-- Prove2me | Theorems.hex_cf.hex_21.Thm_P2M_CrystallineSemistableComparison_HT_H2_Hyp_c1__aeedae0ac64a
-- name    : P2M_CrystallineSemistableComparison_HT_H2_Hyp_c1__aeedae0ac64a
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T23:15:45.978245+00:00
-- url     : https://prove2.me/theorems/cf2159ed-48e5-5c87-a6f7-4e86f1ca061b
-- title:
--   P2 M Crystalline Semistable Comparison HT H2 Hyp c1  aeedae0ac64a: P2 M Crystalline Semistable Comparison HT H2 Hyp c1  aeedae0ac64a
-- statement:
--   The P2 M Crystalline Semistable Comparison HT H2 Hyp c1  aeedae0ac64a construction uses the P2 M Crystalline Semistable Comparison HT H2 Hyp c1  aeedae0ac64a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/HodgeTateResidues/CompId.lean#L210-L214
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/HodgeTateResidues/CompId.lean#L210-L214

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

theorem P2M_CrystallineSemistableComparison_HT_H2_Hyp_c1__aeedae0ac64a (D : E.LineData M.X) (hD : sSup (𝒱D D) = ⊤) (x : Y.Fam M 1 2) (c : Hdg M.q 1 2) (hx : CB.Comp x) (h1 : CB.IsFirstChernClassInFamily D x)
    (h2 : IsDlogFirstChernClass M.q (genD D) c) : (∀ φ, gam S x 1 φ = kC K (φ c)) ∧ ∀ a, a ≠ 1 → gam S x a = 0 := by sorry

alias «CrystallineSemistableComparison».«HT».«H2».«Hyp».«c1'» := P2M_CrystallineSemistableComparison_HT_H2_Hyp_c1__aeedae0ac64a
