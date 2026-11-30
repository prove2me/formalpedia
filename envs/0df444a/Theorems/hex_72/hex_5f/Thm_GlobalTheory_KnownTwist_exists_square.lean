-- Prove2me | Theorems.hex_72.hex_5f.Thm_GlobalTheory_KnownTwist_exists_square
-- name    : GlobalTheory.KnownTwist.exists_square
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:22:01.92886+00:00
-- url     : https://prove2.me/theorems/725f24b9-3afc-5a67-ae73-d7a8e90a7f86
-- title:
--   Known Twist: exists square
-- statement:
--   The Known Twist construction uses the exists square property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/ThetaFrameValueKnownOfTwoTorsionTranslate.lean#L51-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/ThetaFrameValueKnownOfTwoTorsionTranslate.lean#L51-L67

import Mathlib
import Definitions.hex_2f.hex_39.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_GeomIntSelf
import Definitions.hex_b3.hex_b9.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_AtOfNumberField
import Definitions.hex_01.hex_70.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_MemThetaLevelCharDimZero
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_ad.hex_c1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_GenMove
import Definitions.hex_a1.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KeyNormalFormDetRatioTwoTorsionTranslateStatement
import Definitions.hex_66.hex_91.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ThetaFrameValueKnownOfPolarizedPullbackStatement
import Definitions.hex_41.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_DualNumberRingHomExt
import Definitions.hex_ee.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyPBRing
import Definitions.hex_c1.hex_89.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsNormalisedIsoPullbackMulByM
import Definitions.hex_4a.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsNormalisingUnitSimilitudeOrigin
import Definitions.hex_b8.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ThetaFrameValueKnownOfTwoTorsionTranslate
import Theorems.hex_1b.hex_c4.Thm_GlobalTheory_SimilUnit_IsVal_pull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.KeyPow GlobalTheory.KeyFam GlobalTheory.ZM GlobalTheory.AbLaw
noncomputable section
open GlobalTheory GlobalTheory.KnownTwist
open GlobalTheory.KeyEq (trl IsTrl)
variable {X X' Y Y' Z : Scheme.{0}} {L : LB X} {L' : LB X'} {K : Type} [Fintype K]

theorem GlobalTheory.KnownTwist.exists_square {A A' B B' : Scheme.{0}} {M : LB A} {M' : LB A'} {N : LB B} {N' : LB B'} (hM : M.IsLB)
    (hM' : M'.IsLB) (hN : N.IsLB) (hN' : N'.IsLB) {F : A' ⟶ A} {G : B' ⟶ B} {φ : B ⟶ A} {φ' : B' ⟶ A'}
    (hsq : φ' ≫ F = G ≫ φ) {u : LB.Iso M' (M.pull F)} {v : LB.Iso N (M.pull φ)} {v' : LB.Iso N' (M'.pull φ')}
    (hu : PGen u) (hv : PGen v) (hv' : PGen v') :
    ∃ w : LB.Iso N' (N.pull G), PGen w ∧ ∀ (Z : Scheme.{0}) (f : Z ⟶ B') (z : Z) j i i' k, φ (G (f z)) ∈ M.U j →
      G (f z) ∈ N.U i → φ' (f z) ∈ M'.U i' → f z ∈ N'.U k →
      gw v (f ≫ G) z j i * gw w f z i k = gw u (f ≫ φ') z j i' * gw v' f z i' k := by sorry
