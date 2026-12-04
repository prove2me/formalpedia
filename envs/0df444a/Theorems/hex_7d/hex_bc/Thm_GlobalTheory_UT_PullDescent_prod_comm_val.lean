-- Prove2me | Theorems.hex_7d.hex_bc.Thm_GlobalTheory_UT_PullDescent_prod_comm_val
-- name    : GlobalTheory.UT.PullDescent.prod_comm_val
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T09:41:34.211201+00:00
-- url     : https://prove2.me/theorems/7dbc6153-a8c4-55e0-b478-0542abadf3f5
-- title:
--   Pull Descent: prod comm val
-- statement:
--   The Pull Descent construction uses the prod comm val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/EqTopOfThick.lean#L208-L252
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/EqTopOfThick.lean#L208-L252

import Mathlib
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_3d.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidSt
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_e7.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ThetaVV
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_d9.hex_85.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullGenPf
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_dc.hex_75.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_RigidifiedIsoRespectsCubeAndSymmetry
import Definitions.hex_ae.hex_82.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ComparisonTorusInvariant
import Definitions.hex_5c.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationPolarisationsAgreeAtLevel
import Definitions.hex_ba.hex_09.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_RelAmpleIffVeryAmpleBy
import Definitions.hex_1c.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_EqTopOfClosedFibre
import Definitions.hex_91.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ConnectedSpaceThickening
import Definitions.hex_08.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_EqTopOfThick
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT
noncomputable section
open GlobalTheory GlobalTheory.UT GlobalTheory.UT.PullDescent
variable {X Y Y₃ E B G P S₀ : Scheme.{0}} {K K' : Type} [Fintype K] [Fintype K'] {ε : K → ℤ}

theorem GlobalTheory.UT.PullDescent.prod_comm_val {M : LB X} (hM : M.IsLB) {φ : K → (Y ⟶ X)} {θ : K' → (Y₃ ⟶ X)} {δ : K' → ℤ}
    (b : LB.Gen (LB.LinComb M φ ε)) (hb : b.IsGen) (c : LB.Gen (LB.LinComb M θ δ)) (hc : c.IsGen)
    (ψ : K' → (P ⟶ Y)) (χ : K → (P ⟶ Y₃)) (h : ∀ i k, ψ i ≫ φ k = χ k ≫ θ i)
    (p : P ⟶ S₀) (e : S₀ ⟶ P) (he : e ≫ p = 𝟙 _) (hp : Function.Surjective p.appTop.hom)
    (nb : ∀ i y J, Good M y J → val b (e ≫ ψ i) y J = 1) (nc : ∀ k y J, Good M y J → val c (e ≫ χ k) y J = 1)
    (Z : Scheme.{0}) (r : Z ⟶ P) (z : Z) (J) (hJ : Good M z J) :
    ∏ i, val b (r ≫ ψ i) z J ^ δ i = ∏ k, val c (r ≫ χ k) z J ^ ε k := by sorry
