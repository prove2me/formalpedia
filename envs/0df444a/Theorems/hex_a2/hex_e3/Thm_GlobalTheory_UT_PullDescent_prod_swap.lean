-- Prove2me | Theorems.hex_a2.hex_e3.Thm_GlobalTheory_UT_PullDescent_prod_swap
-- name    : GlobalTheory.UT.PullDescent.prod_swap
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T20:42:01.400963+00:00
-- url     : https://prove2.me/theorems/a2e3ed36-642d-595f-97ec-b00fe03da36f
-- title:
--   Pull Descent: prod swap
-- statement:
--   The Pull Descent construction uses the prod swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/DescentPowerIsoEndomorphismAbelianPartUniformiza.lean#L115-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/DescentPowerIsoEndomorphismAbelianPartUniformiza.lean#L115-L120

import Mathlib
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_3d.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidSt
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_e7.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ThetaVV
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_08.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_EqTopOfThick
import Definitions.hex_76.hex_51.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_DescentPowerIsoEndomorphismAbelianPartUniformiza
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
open TorusInvariance WCub
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegData R I}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))} {G : Over (Spec (CommRingCat.of R))} [GrpObj G]
  [IsCommMonObj G] (U : UnifPre I D A G) {K : Type} [Fintype K] {ε : K → ℤ}
variable (a : K → (G ⟶ G)) [∀ k, IsMonHom (a k)] (β : LB.Gen (LB.LinComb U.LG.L (fun k => (a k).left) ε))
  (hβ : β.IsGen) (nβ : ∀ y J, Good U.LG.L y J → val β (eSec G) y J = 1)
include hβ nβ
omit hβ nβ

theorem GlobalTheory.UT.PullDescent.prod_swap {V K K' : Type} [CommGroup V] [Fintype K] [Fintype K'] (ε : K → ℤ) (δ : K' → ℤ) (b : K' → V)
    (W : K' → K → V) (c m : K → V) (h₁ : ∏ i, b i ^ δ i = ∏ k, c k ^ ε k) (h₂ : ∀ k, m k = (∏ i, W i k ^ δ i) * c k) :
    ∏ i, (b i * ∏ k, W i k ^ ε k) ^ δ i = ∏ k, m k ^ ε k := by sorry
