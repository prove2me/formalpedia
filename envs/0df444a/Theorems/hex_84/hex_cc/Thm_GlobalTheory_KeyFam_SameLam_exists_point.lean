-- Prove2me | Theorems.hex_84.hex_cc.Thm_GlobalTheory_KeyFam_SameLam_exists_point
-- name    : GlobalTheory.KeyFam.SameLam.exists_point
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T11:55:34.260149+00:00
-- url     : https://prove2.me/theorems/84ccc9f1-ae97-5c60-9161-703bb72fb060
-- title:
--   Same Lam: exists point
-- statement:
--   The Same Lam construction uses the exists point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/PotentiallyKnownOfSameLambdaBundle.lean#L160-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/PotentiallyKnownOfSameLambdaBundle.lean#L160-L187

import Mathlib
import Definitions.hex_2f.hex_39.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_GeomIntSelf
import Definitions.hex_b3.hex_b9.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_AtOfNumberField
import Definitions.hex_01.hex_70.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_MemThetaLevelCharDimZero
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_45.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SqOfCalculus
import Definitions.hex_ee.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyPBRing
import Definitions.hex_7e.hex_68.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_StalkOfAppLEEq
import Definitions.hex_da.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_LbIsoDescendsToSubfieldContainingFinset
import Definitions.hex_52.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsTwoTorsionTranslateSameLambdaBundleStatement
import Definitions.hex_58.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ThetaFrameValueKnownOfTwoTorsionTranslateStatement
import Definitions.hex_82.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_PotentiallyKnownOfSameLambdaBundle
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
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
open GlobalTheory GlobalTheory.KeyFam GlobalTheory.KeyFam.SameLam
open GlobalTheory.ZM.SiegPull

theorem GlobalTheory.KeyFam.SameLam.exists_point (hL : Out.Laws) {K Ω : Type} [Field K] [Field Ω] [IsAlgClosed Ω] (σ : K →+* Ω)
    (Q P : Out.PolAV (Sp K)) (e : P.A ≅ Q.A) [IsMonHom e.hom] (hl : LamIs P.A P.L Q.A (abelian₂ Q.A Q.L) e.hom.left) :
    ∃ (p : Sp Ω ⟶ Q.A.left) (X : Over (Sp Ω)) (ψ : X.left ⟶ P.A.left) (w : X.left ⟶ Q.A.left),
      p ≫ Q.A.hom = spMap σ ∧ IsProd Q.A p p (spMap σ ≫ eSec Q.A) ∧ IsPullback ψ X.hom P.A.hom (spMap σ) ∧
      IsProd Q.A (X.hom ≫ p) (ψ ≫ e.hom.left) w ∧ LBIso (P.L.pull ψ) (Q.L.pull w) := by sorry
