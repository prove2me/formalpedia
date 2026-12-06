-- Prove2me | Theorems.hex_9e.hex_57.Thm_CrystallineSemistableComparison_HT_gen_right
-- name    : CrystallineSemistableComparison.HT.gen_right
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T06:24:47.058486+00:00
-- url     : https://prove2.me/theorems/9e57daa8-87ff-5de7-adfa-4b468bef0f64
-- title:
--   HT: gen right
-- statement:
--   The HT construction uses the gen right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/HodgeTateResidues/TfBaseField.lean#L56-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/HodgeTateResidues/TfBaseField.lean#L56-L63

import Mathlib
import Definitions.hex_30.hex_b8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_KProps
import Definitions.hex_d1.hex_77.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_ResMIncl
import Definitions.hex_d3.hex_ef.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_SplitField
import Definitions.hex_fc.hex_2e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GlobalSerreRelations_gr_aff
import Definitions.hex_52.hex_68.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_TfBaseField
import Theorems.hex_a9.hex_5f.Thm_CrystallineSemistableComparison_B_ClD_h0
import Theorems.hex_1a.hex_f0.Thm_GlobalTheory_CompanionTheory_GrForm_gr_aff
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773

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
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris DividedPowers
universe w v u
open CrystallineSemistableComparison CrystallineSemistableComparison.HT
open Pb CH CrystallineSemistableComparison.Auxff
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C]

theorem CrystallineSemistableComparison.HT.gen_right {F₀ F : C ⥤ ModuleCat.{w} R} (P : Pairing F F₀ F) (o : ∀ T, F₀.obj T)
    (ho : ∀ {T T' : C} (φ : T ⟶ T'), (F₀.map φ).hom (o T) = o T') (hμ : ∀ T x, P.μ T x (o T) = x) (h0) (n : ℕ) (x : H F n) :
    P.cup (Nat.add_zero n) x ((cx F₀).cls (n := 0) (fun s => o _) h0) = x := by sorry
