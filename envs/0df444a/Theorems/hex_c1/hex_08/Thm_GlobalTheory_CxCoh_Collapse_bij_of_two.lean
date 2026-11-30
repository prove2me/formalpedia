-- Prove2me | Theorems.hex_c1.hex_08.Thm_GlobalTheory_CxCoh_Collapse_bij_of_two
-- name    : GlobalTheory.CxCoh.Collapse.bij_of_two
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T22:41:58.588495+00:00
-- url     : https://prove2.me/theorems/c1084dc2-3ece-5c64-bdc4-f92c930a76d9
-- title:
--   Collapse: bij of two
-- statement:
--   The Collapse construction uses the bij of two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FourTermComplexRestrictionBijectiveCollapse.lean#L15-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FourTermComplexRestrictionBijectiveCollapse.lean#L15-L21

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
open GlobalTheory GlobalTheory.CxCoh GlobalTheory.CxCoh.Collapse

theorem GlobalTheory.CxCoh.Collapse.bij_of_two {A B X Y : Type*} (r : A → B) (w : B → X) (s : X → Y) (U : A → X) (E : B → Y)
    (hU : ∀ x, U x = w (r x)) (hE : ∀ y, E y = s (w y))
    (bU : Function.Bijective U) (bE : Function.Bijective E) : Function.Bijective r := by sorry
