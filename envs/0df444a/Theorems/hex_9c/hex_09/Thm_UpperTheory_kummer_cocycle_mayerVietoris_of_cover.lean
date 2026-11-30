-- Prove2me | Theorems.hex_9c.hex_09.Thm_UpperTheory_kummer_cocycle_mayerVietoris_of_cover
-- name    : UpperTheory.kummer_cocycle_mayerVietoris_of_cover
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T23:03:20.924136+00:00
-- url     : https://prove2.me/theorems/9c09129f-560f-5776-80ef-6802dc0ce0d8
-- title:
--   Upper Theory: kummer cocycle mayer Vietoris of cover
-- statement:
--   The Upper Theory construction uses the kummer cocycle mayer Vietoris of cover property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/KummerCocycleMayerVietorisOfCover.lean#L683-L692
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/KummerCocycleMayerVietorisOfCover.lean#L683-L692

import Definitions.hex_3c.hex_db.Def_Development_AutomorphicArithmetic_CupPullbacks_ConstCompSingle
import Definitions.hex_5c.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPropertyCalculusRules
import Definitions.hex_e0.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafSectionsExtAndGlueStatement
import Definitions.hex_21.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleToSheafifyLocallyBijectiveAndLiftStatement
import Definitions.hex_89.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChosenInjectiveResolutionEtaleSheafSectionsExactStatement
import Definitions.hex_12.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCochainEvalOnSimplexBasicPropertiesStatement
import Definitions.hex_ef.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCochainEvEqOfNaturalStatement
import Definitions.hex_9d.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCochainEvalOnSimplexDifferentialValuesStatement
import Definitions.hex_93.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KummerClassOfUnitCocycleNaturalAdditiveStatement
import Definitions.hex_f7.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstChernClassTateTwistCocycleUniqueNaturalAddiStatement
import Definitions.hex_64.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KummerSequenceEtaleTateTwistStatement
import Definitions.hex_41.hex_e7.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_KummerCocycleMayerVietorisOfCover
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC UpperTheory.Pbf
noncomputable section

theorem UpperTheory.kummer_cocycle_mayerVietoris_of_cover :
    ∀ (q : ℕ) [NeZero q] {A B X : Spc} (f : A ⟶ X) (g : B ⟶ X) (L : X ⟶ ofCat (glCat 1)) (w₁ : ∀ T : Scheme.{0}, Sx A 0 T → (Γ(T, ⊤))ˣ)
        (w₂ : ∀ T : Scheme.{0}, Sx B 0 T → (Γ(T, ⊤))ˣ) (u : pullback f g ⟶ sch.obj (Gq q)), Inv q X → Cover2 (ZMod q) f g →
        IsTrivBy (f ≫ L) w₁ → IsTrivBy (g ≫ L) w₂ →
        (∀ (T : Scheme.{0}) (y : Sx (pullback f g) 0 T), Units.map (show T ⟶ Gq q from y.map u).appTop.hom.toMonoidHom (tq q) =
          w₁ T (y.map (pullback.fst f g)) * (w₂ T (y.map (pullback.snd f g)))⁻¹) →
        IsMVd f g (tw q 1) 1 (pull _ u _ _ (kappa q)) ((c1 q L).cast (by norm_num) rfl) ∨
          IsMVd f g (tw q 1) 1 (pull _ u _ _ (kappa q)) (-(c1 q L).cast (by norm_num) rfl) := by sorry
