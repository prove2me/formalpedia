-- Prove2me | Theorems.hex_52.hex_69.Thm_UpperTheory_exists_injective_h1_gm_to_pic
-- name    : UpperTheory.exists_injective_h1_gm_to_pic
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T23:10:56.789776+00:00
-- url     : https://prove2.me/theorems/5269a792-38c4-5570-ab6b-a5124958bc13
-- title:
--   Upper Theory: exists injective h1 gm to pic
-- statement:
--   The Upper Theory construction uses the exists injective h1 gm to pic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/ExistsInjectiveH1GmToPic.lean#L102-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/ExistsInjectiveH1GmToPic.lean#L102-L134

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_89.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChosenInjectiveResolutionEtaleSheafSectionsExactStatement
import Definitions.hex_12.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCochainEvalOnSimplexBasicPropertiesStatement
import Definitions.hex_31.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchClsCocycleSecStatement
import Definitions.hex_55.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PositiveDegreeClassesDieOnEtaleCoverStatement
import Definitions.hex_96.hex_f9.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_PicMain
import Definitions.hex_15.hex_72.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_PicUnit
import Definitions.hex_7a.hex_22.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsUniqueSectionOfEtaleFaithfullyFlatDescent
import Definitions.hex_7f.hex_57.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_UnitSectionsMultiplicativeGroupBijectiveAffine
import Definitions.hex_48.hex_3b.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_MultiplicativeGroupOneCocycleEtaleLocallyCobound
import Definitions.hex_60.hex_e8.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsInjectiveH1GmToPic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
noncomputable section
set_option maxHeartbeats 1000000
open UpperTheory.PicD

theorem UpperTheory.exists_injective_h1_gm_to_pic :
    ∀ (A : Type) [CommRing A], ∃ φ : H ℤ (sp A) Gm 1 →+ Additive (CommRing.Pic A), Function.Injective φ := by sorry
