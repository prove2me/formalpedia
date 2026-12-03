-- Prove2me | Theorems.hex_af.hex_14.Thm_UpperTheory_cpow_succ_eq_cup_of_two_cover
-- name    : UpperTheory.cpow_succ_eq_cup_of_two_cover
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T03:47:56.420268+00:00
-- url     : https://prove2.me/theorems/af1478d2-ebf5-5ba2-8073-b78a82941e22
-- title:
--   Upper Theory: cpow succ eq cup of two cover
-- statement:
--   The Upper Theory construction uses the cpow succ eq cup of two cover property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/CpowSuccEqCupOfTwoCover.lean#L31-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/CpowSuccEqCupOfTwoCover.lean#L31-L43

import Definitions.hex_33.hex_c3.Def_Development_AutomorphicArithmetic_BlowupCategories_SpanScale
import Definitions.hex_ba.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CupProductEqZeroOfVanishingOnCoverStatement
import Definitions.hex_b3.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistCupProductGradedCommStatement
import Definitions.hex_25.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistCupProductAssocStatement
import Definitions.hex_0d.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChosenInjectiveResolutionEtaleSheafBasicPropertiStatement
import Definitions.hex_30.hex_55.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_CpowSuccEqCupOfTwoCover
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC UpperTheory.Pbf UpperTheory.Blow

theorem UpperTheory.cpow_succ_eq_cup_of_two_cover :
    ∀ (q : ℕ) [NeZero q] {U V B : Spc} (g₁ : U ⟶ B) (g₂ : V ⟶ B) (ξ h : Ht q B 2 1), Inv q B → Cover2 (ZMod q) g₁ g₂ →
        pull _ g₁ _ _ ξ = 0 → pull _ g₂ _ _ ξ = pull _ g₂ _ _ h →
        ∀ j : ℕ, cpow q ξ (j + 1) = (cup q (cpow q h j) ξ).cast (by push_cast; ring) (by push_cast; ring) := by sorry
