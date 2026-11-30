-- Prove2me | Theorems.hex_60.hex_6f.Thm_UpperTheory_MayerVietorisKummerChernClass_pull_eq
-- name    : UpperTheory.MayerVietorisKummerChernClass.pull_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T23:03:20.198962+00:00
-- url     : https://prove2.me/theorems/606faaa4-8459-54ee-8d19-99e47c14ee9c
-- title:
--   Mayer Vietoris Kummer Chern Class: pull eq
-- statement:
--   The Mayer Vietoris Kummer Chern Class construction uses the pull eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/KummerCocycleMayerVietorisOfCover.lean#L606-L624
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/KummerCocycleMayerVietorisOfCover.lean#L606-L624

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
open UpperTheory UpperTheory.MayerVietorisKummerChernClass
variable {q : ℕ} [NeZero q]

theorem UpperTheory.MayerVietorisKummerChernClass.pull_eq {A X : Spc} (f : A ⟶ X) (L : X ⟶ ofCat (glCat 1)) (w : ∀ T : Scheme.{0}, Sx A 0 T → (Γ(T, ⊤))ˣ)
    (hX : Inv q X) (h : IsTrivBy (f ≫ L) w)
    (Z : Cocycle ((chains (ZMod q)).obj (EG q)) (res _ (tw q 1)) 2) (hZ : IsC q (fun _ x => lineUnit (pr q) x) Z.1)
    (ζ : Cocycle ((chains (ZMod q)).obj X) (res _ (tw q 1)) 2) (hζ : IsC q (fun _ x => lineUnit L x) ζ.1) :
    (Cochain.ofHom ((chains (ZMod q)).map f)).comp ζ.1 (zero_add 2) =
      (Cochain.ofHom ((chains (ZMod q)).map (Wmap w (inv_map f hX) h.1))).comp Z.1 (zero_add 2) := by sorry
