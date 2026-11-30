-- Prove2me | Theorems.hex_d6.hex_2b.Thm_GlobalTheory_EllipticKey_hasDerivAt_originFn
-- name    : GlobalTheory.EllipticKey.hasDerivAt_originFn
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T10:06:08.892182+00:00
-- url     : https://prove2.me/theorems/d62b2eea-8733-5a01-9074-5aebbe3a7f22
-- title:
--   Elliptic Key: has Deriv At origin Fn
-- statement:
--   The Elliptic Key construction uses the has Deriv At origin Fn property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/ExistsEllipticKeyDataValueEqDiscriminant.lean#L161-L231
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/ExistsEllipticKeyDataValueEqDiscriminant.lean#L161-L231

import Mathlib
import Definitions.hex_21.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_KaRuleK
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_46.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_IsPluriharmonicSiegel
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_d6.hex_71.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_ExistsUniqueEqConstMulEllTheta
import Definitions.hex_11.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyInIsoElliptic
import Definitions.hex_9f.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_DifferentiableAtDerivAtZero
import Definitions.hex_69.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsConstOfSqMulTendstoZero
import Definitions.hex_55.hex_74.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsPeriodPairOfLatticeInLine
import Definitions.hex_b4.hex_30.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsWeierstrassCoordinatesOnLine
import Definitions.hex_af.hex_76.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsVariableChangeEqLatticeCurve
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_ef.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsEllipticKeyDataValueEqDiscriminant
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open GlobalTheory.KeyPow GlobalTheory.KeyKa
noncomputable section
open GlobalTheory GlobalTheory.EllipticKey
open Filter Topology GlobalTheory.WeierstrassCurve

theorem GlobalTheory.EllipticKey.hasDerivAt_originFn {R : Type} [CommRing R] (W : WeierstrassCurve R) (s : R →+* ℂ) {A : Over (Sp ℂ)} [GrpObj A]
    {L : LB A.left} (hL : L.IsLB) {g : ℕ} (u : HolUnif A L g) (φ : A.left ⟶ scheme W)
    (he : eSec A ≫ φ = spMap s ≫ zero W) (w : LB.Iso L ((originLB W).pull φ)) (th : L.Sec) (θ : (Fin g → ℂ) → ℂ)
    (hθ : u.IsFn th θ)
    (hth : ∀ (j : ((originLB W).pull φ).ι) (i : L.ι)
      (h : ((originLB W).pull φ).U j ⊓ L.U i ≤ φ ⁻¹ᵁ (originLB W).U (j PUnit.unit)),
      (φ.appLE _ _ h).hom ((originSec W).f (j PUnit.unit)) =
        (show Γ(A.left, ((originLB W).pull φ).U j ⊓ L.U i) from (w.s (j, i)).val) * resG _ inf_le_right (th.f i))
    (hrig : ∀ j i, ⊤ ≤ eSec A ⁻¹ᵁ (((originLB W).pull φ).U j ⊓ L.U i) →
      valAt' (eSec A) (((originLB W).pull φ).U j ⊓ L.U i) (w.s (j, i)).val * u.fr i 0 = 1)
    (v : epsR ℂ ⟶ A)
    (h : IsUnimodularSol (W.map ((algebraMap ℂ (DualNumber ℂ)).comp s)) ![DualNumber.eps, -1, 0])
    (hv : v.left ≫ φ = ptHom W ((algebraMap ℂ (DualNumber ℂ)).comp s) ![DualNumber.eps, -1, 0] h)
    (w₀ : Fin g → ℂ) (hd : u.IsDiff w₀ v) : HasDerivAt (fun t : ℂ => θ (t • w₀)) (-1) 0 := by sorry
