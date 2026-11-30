-- Prove2me | Theorems.hex_89.hex_95.Thm_GlobalTheory_AddLevel_at_points
-- name    : GlobalTheory.AddLevel.at_points
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T07:41:58.88747+00:00
-- url     : https://prove2.me/theorems/89952b5c-d218-56d5-8251-6b220f3e2aa0
-- title:
--   Add Level: at points
-- statement:
--   The Add Level construction uses the at points property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/TorusCoordinateSumDifferenceAdditionFactor.lean#L152-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/TorusCoordinateSumDifferenceAdditionFactor.lean#L152-L187

import Mathlib
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_bc.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PsiScal
import Definitions.hex_99.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsUniqueSamePt
import Definitions.hex_19.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorusCoordAdd
import Definitions.hex_31.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AdditionFactorThroughCubicalEvenIso
import Definitions.hex_c4.hex_65.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CubCoordMulMulInv
import Definitions.hex_72.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorusCoordinateSumDifferenceAdditionFactor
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
open GlobalTheory GlobalTheory.AddLevel
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegPre R}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))} {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G]
  {e : ℕ}

theorem GlobalTheory.AddLevel.at_points (hGF : GlobalFnsSt) (U : PreU I D A G) (θ : U.SecGT (𝟙_ _) 1) (f₀ : ∀ α, SecBT D (𝟙_ _) 1 α) (r : R)
    (n : ℕ) (σ σ' : Fin n → U.SecGT (𝟙_ _) 2) (f f' : Fin n → ∀ α, SecBT D (𝟙_ _) 2 α) (hA : U.AddG θ r σ σ')
    (hθ : U.ExpT (𝟙_ _) 1 θ f₀) (hσ : ∀ i, U.ExpT (𝟙_ _) 2 (σ i) (f i) ∧ U.ExpT (𝟙_ _) 2 (σ' i) (f' i)) (e : ℕ) :
    ∃ s₀ : Finset D.X, ∀ (T' : Over (Spec (CommRingCat.of (R ⧸ I ^ (e + 1))))) (x' y' : T' ⟶ thickObj R I e G)
      (x y : (Over.map (thick R I e)).obj T' ⟶ D.P.A), x = toB (U.gt e) T' x' → y = toB (U.gt e) T' y' →
      ∀ (z : ((Over.map (thick R I e)).obj T').left) (J), Good D.P.L z J →
      (∀ a ∉ s₀, sval (f₀ a) (lift (toUnit _) (x * y)).left z J = 0 ∧
        sval (f₀ a) (lift (toUnit _) (x * y⁻¹)).left z J = 0) ∧ ∀ s : Finset D.X, s₀ ⊆ s →
      ∑ α ∈ s, ∑ β ∈ s, (∑ i, sval (f i α) (lift (toUnit _) x).left z J * sval (f' i β) (lift (toUnit _) y).left z J) *
        ((val (Z := ((Over.map (thick R I e)).obj T').left) ((U.gt e).t α) x'.left z J).val *
          (val (Z := ((Over.map (thick R I e)).obj T').left) ((U.gt e).t β) y'.left z J).val) =
      ∑ a ∈ s₀, ∑ b ∈ s₀, gs (𝟙 _) z ⊤ (scal ((Over.map (thick R I e)).obj T').hom r) * (kapV D a b z J x y).val *
        (sval (f₀ a) (lift (toUnit _) (x * y)).left z J * sval (f₀ b) (lift (toUnit _) (x * y⁻¹)).left z J) *
        ((val (Z := ((Over.map (thick R I e)).obj T').left) ((U.gt e).t (a + b)) x'.left z J).val *
          (val (Z := ((Over.map (thick R I e)).obj T').left) ((U.gt e).t (a - b)) y'.left z J).val) := by sorry
