-- Prove2me | Theorems.hex_7a.hex_de.Thm_GlobalTheory_CM_FamCompare_typings_agree
-- name    : GlobalTheory.CM.FamCompare.typings_agree
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T23:04:23.485222+00:00
-- url     : https://prove2.me/theorems/7ade62b5-6404-57f7-8a41-edb5f7484c0e
-- title:
--   Fam Compare: typings agree
-- statement:
--   The Fam Compare construction uses the typings agree property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/PrincipalRootReZeroImSq.lean#L620-L660
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/PrincipalRootReZeroImSq.lean#L620-L660

import Mathlib
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_31.hex_f5.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_EllipticFibrePrincipalData
import Definitions.hex_4a.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsKroneckerCharIff
import Definitions.hex_56.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsEtaMeanOfIsKroneckerChar
import Definitions.hex_3a.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsConjAction
import Definitions.hex_9a.hex_24.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniformisationOfPoint
import Definitions.hex_24.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_T2SpacePtsOverOfIsSeparated
import Definitions.hex_72.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsDerivAt0NotIsDerivAlong
import Definitions.hex_78.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PrincipalRootReZeroImSq
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj ComplexConjugate
noncomputable section
open GlobalTheory GlobalTheory.CM GlobalTheory.CM.FamCompare
open GlobalTheory.IndefiniteRowSideFullHecke
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}

theorem GlobalTheory.CM.FamCompare.typings_agree (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) :
    (∀ χ : DirichletCharacter ℂ H.d, (IsKroneckerChar χ ↔ χ = EllipticFibrePrincipalData.chi H) ∧
      (IsKroneckerChar χ → logOm E χ = (EllipticFibrePrincipalData.logOm H : ℝ))) ∧
    (∀ (R R' : Type) [CommRing R] [CommRing R'] (ω : R) (ω' : R') (C' : Ell H R' ω') (C : Ell H R ω) (f : R →+* R')
      (φ : C'.P.A.left ⟶ C.P.A.left), EllMap C' C f φ ↔ EllipticFibrePrincipalData.IsEllFibre f C C' φ) ∧
    (∀ (R : Type) [CommRing R] (ω : R) (C : Ell H R ω) (s : R →+* ℂ), C.IsPrincipalAt s ↔ EllipticFibrePrincipalData.IsPrincipalAt C s) ∧
    (∀ (M : Type) [Field M] [NumberField M] (ω : 𝓞 M) (C : Ell H (𝓞 M) ω),
      (∀ x, C.HasPeriod x ↔ EllipticFibrePrincipalData.IsLogPeriod C x) ∧
      ∀ (χ : DirichletCharacter ℂ H.d) (K : Type) [Field K] [NumberField K], IsKroneckerChar χ →
        Module.finrank ℚ K = 2 → discr K = -H.d → (C.HasPeriod (logOm K χ).re ↔ EllipticFibrePrincipalData.HasPeriod C)) ∧
    (∀ (R : Type) [CommRing R] (ω : R) (C : Ell H R ω) (T : PAT H (Sp R)) (D : Datum H) (L : Submodule (𝓞 E) D.La)
      (φ : L → (C.P.A ⟶ T.t.G)) (ε : ℤˣ) (h : D.La → D.La → OK H), (IsKForm D ε h ↔ h = EllipticFibrePrincipalData.kForm D ε true) ∧
      (IsKForm D ε h → (IsFam C T h L φ ↔ EllipticFibrePrincipalData.IsHomFam C T.t L ε true φ) ∧
        (IsFam (conjEll C) T h L φ ↔ EllipticFibrePrincipalData.IsHomFam C T.t L ε false φ))) ∧
    (∀ (S : Scheme.{0}) (I : Type) [Fintype I] (B : I → Over S) [∀ i, GrpObj (B i)] (A : Over S) [GrpObj A]
      [IsCommMonObj A] (φ : ∀ i, B i ⟶ A), (∀ i, IsMonHom (φ i)) → ∀ (k : Type) [Field k] (t : Sp k ⟶ S),
      OntoAt φ t ↔ ∀ y : Over.mk t ⟶ A, ∃ x : ∀ i, Over.mk t ⟶ B i, y = ∏ i, x i ≫ φ i) ∧
    (∀ (R : Type) [CommRing R] (T : PAT H (Sp R)) (σ : R →+* ℂ) (D : Datum H) (g : ℕ) (ty : Fin g → (E →+* ℂ))
      (Pe : D.La →+ (Fin g → ℂ)) (e : (Fin g → ℂ) → (Over.mk (spMap σ) ⟶ T.t.G)),
      IsExp T σ D ty Pe e ↔ EllipticFibrePrincipalData.IsExp T.t (spMap σ) D ty Pe e) ∧
    (∀ (D : Datum H) (g : ℕ) (ty : Fin g → (E →+* ℂ)) (p q : ℕ),
      (∀ (Pe : D.La →+ (Fin g → ℂ)) (hP : IsPeriod D ty Pe),
        (∀ Λ : ℝ, ∃ e : {Z : CMLat hP p q // (D.p = p ∧ D.q = q) ∧ ∀ j (τ : E →+* ℂ), √‖τ (Z.hh j : E)‖ ≤ Λ} ≃
            {X : Blocks D p q // EllipticFibrePrincipalData.IsLatData X.1 X.2.1 D X.2.2.1 X.2.2.2.1 X.2.2.2.2.1 X.2.2.2.2.2 Λ ∧
              EllipticFibrePrincipalData.IsPointOf X.2.2.1 X.2.2.2.1 ty Pe}, ∀ Z, (e Z).1 = blocks Z.1) ∧
        ∀ Z : CMLat hP p q, ∃ Λ : ℝ, ∀ j (τ : E →+* ℂ), √‖τ (Z.hh j : E)‖ ≤ Λ) ∧
      (IsTypeFn H D.p D.q ty → ∀ (X : Blocks D p q) (Λ : ℝ),
        EllipticFibrePrincipalData.IsLatData X.1 X.2.1 D X.2.2.1 X.2.2.2.1 X.2.2.2.2.1 X.2.2.2.2.2 Λ ↔
          ∃ (Pe : D.La →+ (Fin g → ℂ)) (hP : IsPeriod D ty Pe) (Z : CMLat hP p q),
            blocks Z = X ∧ (D.p = p ∧ D.q = q) ∧ ∀ j (τ : E →+* ℂ), √‖τ (Z.hh j : E)‖ ≤ Λ)) ∧
    (∀ (K : Type) [Field K] [NumberField K] (δ : ℝ), (∀ x : KeyIn K, IsThetaDeg x δ ↔ EllipticFibrePrincipalData.IsThetaDegOn x δ) ∧
      ∀ P : Out.PolAV (Sp (𝓞 K)),
        (∃ (F : GenFib P) (hg : _) (rig : _) (hr : _) (th : _) (hth : _), IsThetaDeg (F.key hg rig hr th hth) δ) ↔
          EllipticFibrePrincipalData.IsThetaDeg P δ) := by sorry
