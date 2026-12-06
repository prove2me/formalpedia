-- Prove2me | Theorems.hex_6b.hex_8f.Thm_GlobalTheory_SplitAtTrait_split_of_galois
-- name    : GlobalTheory.SplitAtTrait.split_of_galois
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T20:29:10.601469+00:00
-- url     : https://prove2.me/theorems/6b8f0718-1666-5271-92ba-c0db434f62a7
-- title:
--   Split At Trait: split of galois
-- statement:
--   The Split At Trait construction uses the split of galois property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ClosedFibreSplitOfArcDataFiniteExtension.lean#L211-L293
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ClosedFibreSplitOfArcDataFiniteExtension.lean#L211-L293

import Mathlib
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_0f.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsIsoPairOfEq
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_e7.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomBaseChangeBijectiveOfLeNilradical
import Definitions.hex_3a.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_QkToAkInjective
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
import Definitions.hex_d5.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GenRelNeZero
import Definitions.hex_44.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsCompleteDVRResidueGaloisAutomorphismsStatement
import Definitions.hex_b5.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ArcDatumMatchLengthSymmPreimagesStatement
import Definitions.hex_aa.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorusPointWithCharactersIffPullDegStatement
import Definitions.hex_56.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSplitTorusExtensionDescentGaloisInvariantStatement
import Definitions.hex_c2.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ClosedFibreSplitOfArcDataFiniteExtension
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.LN
noncomputable section
open GlobalTheory GlobalTheory.SplitAtTrait
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {D : Datum H} {l : Level H} {Xo : Moduli D l} {c : Coeff l} {W₀ : ValuationSubring ℂ}
  {Y : Model Xo c (c.V W₀).subtype} {O' : Type} [CommRing O'] [IsDomain O'] [CharZero O'] {b : c.V W₀ →+* O'}
  {a : ArcIn D l (c.V W₀).subtype O' b}
set_option maxHeartbeats 1600000

theorem GlobalTheory.SplitAtTrait.split_of_galois (hL : Laws) (h2 : Laws2) (h3 : Laws3) (h4 : Laws4) (h5 : Laws5) (h6 : Laws6) {V R : Type}
    [CommRing V] [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {I : Ideal R} (hR : AdmBase R I)
    (hI : I = IsLocalRing.maximalIdeal R) (f : O' →+* V) (u : V) (χ : Sp V ⟶ Y.X) (t : SAB H (Sp V))
    (m : SABMap t Y.t χ) (g : V →+* R) (hf : ∀ x, x ≠ 0 → IsUnit (g (f x))) (hu : ¬ IsUnit (g u))
    (W : ArcWit Y a I (g.comp f) (g u) (spMap g ≫ χ)) (y : Sp (FractionRing R) ⟶ Xo.XF c)
    (hy : y ≫ Y.j = jK R ≫ spMap g ≫ χ) (k : Type) [Field k] (p : V →+* k) [(I ^ (0 + 1)).IsMaximal]
    (α : k →+* R ⧸ I ^ (0 + 1)) (hα : α.comp p = (Ideal.Quotient.mk _).comp g)
    (hG : letI := Ideal.Quotient.field (I ^ (0 + 1)); letI := α.toAlgebra
      FiniteDimensional k (R ⧸ I ^ (0 + 1)) ∧ IsGalois k (R ⧸ I ^ (0 + 1)) ∧
        ∀ τ : (R ⧸ I ^ (0 + 1)) ≃ₐ[k] (R ⧸ I ^ (0 + 1)), ∃ σ : R ≃+* R, (∀ x, σ (g x) = g x) ∧
          ∀ x, Ideal.Quotient.mk _ (σ x) = τ (Ideal.Quotient.mk _ x)) :
    ∃ S : SplitExt (Sp k), S.IsGt ((Over.pullback (spMap p)).obj t.G) := by sorry
