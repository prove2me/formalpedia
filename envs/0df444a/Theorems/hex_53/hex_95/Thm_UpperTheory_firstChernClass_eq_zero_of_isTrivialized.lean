-- Prove2me | Theorems.hex_53.hex_95.Thm_UpperTheory_firstChernClass_eq_zero_of_isTrivialized
-- name    : UpperTheory.firstChernClass_eq_zero_of_isTrivialized
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T23:51:04.268463+00:00
-- url     : https://prove2.me/theorems/53953941-9aed-5a08-9b27-de05594a1051
-- title:
--   Upper Theory: first Chern Class eq zero of is Trivialized
-- statement:
--   The Upper Theory construction uses the first Chern Class eq zero of is Trivialized property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/FirstChernClassEqZeroOfIsTrivialized.lean#L496-L499
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/FirstChernClassEqZeroOfIsTrivialized.lean#L496-L499

import Definitions.hex_3c.hex_db.Def_Development_AutomorphicArithmetic_CupPullbacks_ConstCompSingle
import Definitions.hex_e0.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafSectionsExtAndGlueStatement
import Definitions.hex_89.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChosenInjectiveResolutionEtaleSheafSectionsExactStatement
import Definitions.hex_12.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCochainEvalOnSimplexBasicPropertiesStatement
import Definitions.hex_ef.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCochainEvEqOfNaturalStatement
import Definitions.hex_9d.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCochainEvalOnSimplexDifferentialValuesStatement
import Definitions.hex_ed.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPrimitiveRootAndRootsOfUnityStatement
import Definitions.hex_15.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsKummerTorsorSplittingKummerTorsorSplittingStatement
import Definitions.hex_f7.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstChernClassTateTwistCocycleUniqueNaturalAddiStatement
import Definitions.hex_b0.hex_7a.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_FirstChernClassEqZeroOfIsTrivialized
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC UpperTheory.Pbf

theorem UpperTheory.firstChernClass_eq_zero_of_isTrivialized :
    ∀ (q : ℕ) [NeZero q] {X : Spc} (L : X ⟶ ofCat (glCat 1)) (w : ∀ T : Scheme.{0}, Sx X 0 T → (Γ(T, ⊤))ˣ), Inv q X → IsTrivBy L w → c1 q L = 0 := by sorry
