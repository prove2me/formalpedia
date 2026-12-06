-- Prove2me | Theorems.hex_56.hex_36.Thm_P2M_CrystallineSemistableComparison_HT_pt_id__0c4a2a8f1d49
-- name    : P2M_CrystallineSemistableComparison_HT_pt_id__0c4a2a8f1d49
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T06:24:32.271865+00:00
-- url     : https://prove2.me/theorems/5636e27e-6689-59bc-8fe1-6eae8324f92e
-- title:
--   P2 M Crystalline Semistable Comparison HT pt id  0c4a2a8f1d49: P2 M Crystalline Semistable Comparison HT pt id  0c4a2a8f1d49
-- statement:
--   The P2 M Crystalline Semistable Comparison HT pt id  0c4a2a8f1d49 construction uses the P2 M Crystalline Semistable Comparison HT pt id  0c4a2a8f1d49 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/HodgeTateResidues/TfBaseField.lean#L111-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/HodgeTateResidues/TfBaseField.lean#L111-L115

import Mathlib
import Definitions.hex_30.hex_b8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_KProps
import Definitions.hex_d1.hex_77.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_ResMIncl
import Definitions.hex_d3.hex_ef.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_SplitField
import Definitions.hex_fc.hex_2e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GlobalSerreRelations_gr_aff
import Definitions.hex_52.hex_68.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_TfBaseField
import Theorems.hex_1a.hex_f0.Thm_GlobalTheory_CompanionTheory_GrForm_gr_aff
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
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
variable {K : Type} [CommRing K] {X Y Z : Scheme.{0}}

theorem P2M_CrystallineSemistableComparison_HT_pt_id__0c4a2a8f1d49 {q : X ⟶ Spec (CommRingCat.of K)} {B₀ : Type} [CommRing B₀] (J : Ideal B₀) (h)
    (y : (smFun X q).Pt.obj (CommRingCat.of (B₀ ⧸ J))) :
    (smFun X q).Pt.map (CommRingCat.ofHom (Ideal.quotientMap J (RingHom.id B₀) h)) y = y := by sorry

alias «CrystallineSemistableComparison».«HT».«pt_id'» := P2M_CrystallineSemistableComparison_HT_pt_id__0c4a2a8f1d49
