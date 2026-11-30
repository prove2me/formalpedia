-- Prove2me | Theorems.hex_68.hex_65.Thm_GlobalTheory_KeyGalDesc_exists_keyPB_pair
-- name    : GlobalTheory.KeyGalDesc.exists_keyPB_pair
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T10:24:17.449684+00:00
-- url     : https://prove2.me/theorems/6865beff-b6b2-485c-aec3-d4c1d57fcecb
-- title:
--   Key Gal Desc: exists key PB pair
-- statement:
--   The Key Gal Desc construction uses the exists key PB pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/ExistsKeyPBPair.lean#L89-L184
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/ExistsKeyPBPair.lean#L89-L184

import Mathlib
import Definitions.hex_21.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_KaRuleK
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_46.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_IsPluriharmonicSiegel
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_ba.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KeyPBId
import Definitions.hex_7e.hex_68.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_StalkOfAppLEEq
import Definitions.hex_41.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_DualNumberRingHomExt
import Definitions.hex_ee.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyPBRing
import Definitions.hex_09.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_LieCombBaseChange
import Definitions.hex_6b.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyPBPair
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.KeyGalDesc
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.KeyPow GlobalTheory.KeyKa

theorem GlobalTheory.KeyGalDesc.exists_keyPB_pair {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (P : Out.PolAV (Sp R))
    (hg rig hr th hth v hv th' hth' v' hv') (a : R) (Mx : Matrix (Fin P.g) (Fin P.g) R)
    (ha : ∀ i, LB.Sec.f th' i = constFn P.A.hom _ a * LB.Sec.f th i) (hM : ∀ i, IsLieComb (Mx i) v (v' i)) :
    ∃ (Q : Out.PolAV (Sp R')) (hg₁ : _) (rig₁ : _) (hr₁ : _) (th₁ : _) (hth₁ : _) (v₁ : _) (hv₁ : _) (th₁' : _) (hth₁' : _)
      (v₁' : _) (hv₁' : _) (Mx₁ : Matrix (Fin Q.g) (Fin Q.g) R'),
      KeyPB ⟨Q, hg₁, rig₁, hr₁, th₁, hth₁, v₁, hv₁⟩ ⟨P, hg, rig, hr, th, hth, v, hv⟩ f ∧
      KeyPB ⟨Q, hg₁, rig₁, hr₁, th₁', hth₁', v₁', hv₁'⟩ ⟨P, hg, rig, hr, th', hth', v', hv'⟩ f ∧
      (∀ i, LB.Sec.f th₁' i = constFn Q.A.hom _ (f a) * LB.Sec.f th₁ i) ∧ (∀ i, IsLieComb (Mx₁ i) v₁ (v₁' i)) ∧
      Mx₁.det = f Mx.det := by sorry
