-- Prove2me | Theorems.hex_7d.hex_6b.Thm_GlobalTheory_CxCoh_collapse_resMap_bij
-- name    : GlobalTheory.CxCoh.collapse_resMap_bij
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:42:38.733339+00:00
-- url     : https://prove2.me/theorems/7d6b7645-8b0e-4362-a237-5e724710d915
-- title:
--   Cx Coh: collapse res Map bij
-- statement:
--   The Cx Coh construction uses the collapse res Map bij property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FourTermComplexRestrictionBijectiveCollapse.lean#L111-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FourTermComplexRestrictionBijectiveCollapse.lean#L111-L147

import Mathlib
import Definitions.hex_5f.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PullbackBijectiveDegreesOneTwo
import Definitions.hex_65.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JoinedMapsAgreeCohomologyZeroOneInstancesStatement
import Definitions.hex_41.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JoinedMapsAgreeCohomologyTwoInstancesStatement
import Definitions.hex_c5.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VerticalH0BijectiveH1InjectiveUniversesStatement
import Definitions.hex_97.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VerticalH1SurjectiveUniversesStatement
import Definitions.hex_ac.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VerticalH2InjectiveAllUniversesStatement
import Definitions.hex_00.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VerticalH2SurjectiveUniversesStatement
import Definitions.hex_dd.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FourTermComplexRestrictionBijectiveCollapse
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory GlobalTheory.CxCoh
set_option autoImplicit false
noncomputable section
open GlobalTheory.CxCoh.Collapse

theorem GlobalTheory.CxCoh.collapse_resMap_bij : ∀ (C : Type 1) [Category.{0} C] (D : Type) [Category.{0} D] (K : Cx C) (ℓ : D ⥤ C)
    (q : C ⥤ D) (S : C ⥤ C) (u : 𝟭 C ⟶ S) (w : q ⋙ ℓ ⟶ S) (ε : 𝟭 D ⟶ ℓ ⋙ q), (∀ T, K.QAt (u.app T)) →
    (∀ U, K.QAt (ℓ.map (ε.app U) ≫ w.app (ℓ.obj U))) → (K.resMap ℓ).Bij := by sorry
