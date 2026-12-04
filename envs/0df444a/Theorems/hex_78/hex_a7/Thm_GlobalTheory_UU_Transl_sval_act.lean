-- Prove2me | Theorems.hex_78.hex_a7.Thm_GlobalTheory_UU_Transl_sval_act
-- name    : GlobalTheory.UU.Transl.sval_act
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T22:50:51.437653+00:00
-- url     : https://prove2.me/theorems/78a7edcc-4bb9-53ac-b0d9-79c0d9ed0ca5
-- title:
--   Transl: sval act
-- statement:
--   The Transl construction uses the sval act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/TorsionTranslationActsOnExpansions.lean#L300-L338
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/TorsionTranslationActsOnExpansions.lean#L300-L338

import Mathlib
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_99.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsUniqueSamePt
import Definitions.hex_19.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorusCoordAdd
import Definitions.hex_2e.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniquePullB
import Definitions.hex_5b.hex_76.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpFLinear
import Definitions.hex_17.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUnitLevels
import Definitions.hex_9d.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ThetaGrpActIterateEqOfPowEqOne
import Definitions.hex_7d.hex_36.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsGenOfIso
import Definitions.hex_9d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsLevelPoint
import Definitions.hex_68.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SvalEqZeroOfWeightSum
import Definitions.hex_f1.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CombBijective
import Definitions.hex_5c.hex_77.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_FourierJacobiExpansionOverFieldInjective
import Definitions.hex_ec.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorsionTranslationActsOnExpansions
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU
noncomputable section
open GlobalTheory GlobalTheory.UU GlobalTheory.UU.Transl
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegPre R}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))} {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G]
  {U : PreU I D A G} {T : Over (Spec (CommRingCat.of R))} {F : Type} [Field F] [Algebra (FractionRing R) F]
open ReciprocityTheory.ChartRestriction.G.DVR

theorem GlobalTheory.UU.Transl.sval_act {φ : TF (R := R) F ⟶ T} {x : T ⟶ G} {N : ℕ} (θ : ThetaGrp A.A A.L (N : ℤ) (TFK (R := R) F))
    (h : U.SamePt θ.pt (φ ≫ x))
    {v : LB.Gen (LB.LinComb U.P.L.L (K := Fin 2) ![(snd T G).left, ((fst T G ≫ x) * snd T G).left] ![(N : ℤ), -(N : ℤ)])}
    {c₀ : Γ(Spec (CommRingCat.of F), ⊤)ˣ}
    (hc : ∀ (z : (TFK (R := R) F ⊗ A.A).left) (JA) (JG), Good A.L z JA → Good U.P.L.L z JG →
      wa U z JA JG (snd _ _) ^ (N : ℤ) * val (L := A.L) θ.φ (𝟙 _) z JA =
        gm (fst (TFK (R := R) F) A.A).left z ⊤ c₀ *
          val (Z := (TFK (R := R) F ⊗ A.A).left) v (lift (genτ A φ) (genHom U _ (snd (TFK (R := R) F) A.A))).left z JG *
          wa U z JA JG (translPt A.A θ.pt) ^ (N : ℤ))
    {t t' : LB.Sec (LPow A.A A.L (N : ℤ) (TFK (R := R) F))} (hact : IsActOf A.A A.L (N : ℤ) θ t t')
    {n : ℕ} {c : Fin n → F} {σ : Fin n → U.SecGT (𝟙_ _) N}
    (hE : ∀ (Z : Scheme.{0}) (rA : Z ⟶ (TFK (R := R) F ⊗ A.A).left) (y : Z ⟶ ((Over.pullback (jK R)).obj G).left)
      (rG : Z ⟶ (𝟙_ _ ⊗ G).left), rA ≫ (snd _ A.A).left = y ≫ U.gen.hom.left →
      rG ≫ (snd _ G).left = y ≫ pullback.fst G.hom (jK R) →
      ∀ (z : Z) (JA) (JG), Good A.L z JA → Good U.P.L.L z JG →
        (gw U.wA y z (JG (y ≫ pullback.fst G.hom (jK R))) (fun _ => JA (y ≫ U.gen.hom.left))).val ^ N *
            sval (L := A.L) (φ := fun _ : Fin 1 => (snd (TFK (R := R) F) A.A).left) (ε := fun _ => (N : ℤ)) t rA z JA =
          ∑ i, gs rA z ⊤ (scal (fst (TFK (R := R) F) A.A).left (c i)) * sval (σ i) rG z JG)
    {σ' : Fin n → U.SecGT T N}
    (hσ : ∀ i (T' : Over (Spec (CommRingCat.of R))) (τ : T' ⟶ T) (y : T' ⟶ G) (z : T'.left) (J), Good U.P.L.L z J →
      sval (σ' i) (lift τ y).left z J =
        sval (σ i) (lift (toUnit T') ((τ ≫ x) * y)).left z J * (val v (lift τ y).left z J).val)
    {u : Fin n → LB.Sec (LPow A.A A.L (N : ℤ) (TFK (R := R) F))} (hu : ∀ i, U.PullG F φ N (σ' i) (u i))
    (z) (JA) (hA : Good A.L z JA) : sval (L := A.L) t' (𝟙 _) z JA =
      ∑ i, gs (𝟙 _) z ⊤ (scal (fst (TFK (R := R) F) A.A).left
        ((Scheme.ΓSpecIso (CommRingCat.of F)).hom.hom c₀.val * c i)) * sval (L := A.L) (u i) (𝟙 _) z JA := by sorry
