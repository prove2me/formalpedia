-- Prove2me | Theorems.hex_b4.hex_b2.Thm_GlobalTheory_UT_PullDescent_exists_descent
-- name    : GlobalTheory.UT.PullDescent.exists_descent
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T08:10:36.864937+00:00
-- url     : https://prove2.me/theorems/b4b2c378-5c59-5b8b-872d-0eaffe18772a
-- title:
--   Pull Descent: exists descent
-- statement:
--   The Pull Descent construction uses the exists descent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/DescentPowerIsoEndomorphismAbelianPartUniformiza.lean#L280-L347
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/DescentPowerIsoEndomorphismAbelianPartUniformiza.lean#L280-L347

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
open TorusInvariance
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegData R I}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))} {G : Over (Spec (CommRingCat.of R))} [GrpObj G]
  [IsCommMonObj G] (U : UnifPre I D A G) {K : Type} [Fintype K] {ε : K → ℤ}

theorem GlobalTheory.UT.PullDescent.exists_descent (hG : GlobalFnsSt) (hS : IsSemiAbelian G) [IsAdicComplete I R]
    (hε : ∀ (V : Type) [CommGroup V] (c : V), ∏ k, c ^ ε k = 1)
    (a : K → (G ⟶ G)) [∀ k, IsMonHom (a k)] (b : K → (D.toPre.P.A ⟶ D.toPre.P.A)) [∀ k, IsMonHom (b k)]
    (hq : ∀ e k, (Over.pullback (thick R I e)).map (a k) ≫ (U.gt e).q =
      (U.gt e).q ≫ (Over.pullback (thick R I e)).map (b k))
    {φ : K → (G.left ⟶ G.left)} (hφ : ∀ k, (a k).left = φ k)
    {ψ : K → (D.toPre.P.A.left ⟶ D.toPre.P.A.left)} (hψ : ∀ k, (b k).left = ψ k)
    (β : LB.Gen (LB.LinComb U.LG.L φ ε)) (hβ : β.IsGen)
    (hn : LB.Gen.Corr U.LG.L _ _ _ _ (LB.pullGen U.LG.L _ _ β (eSec G)) (LB.oneGen U.LG.L)) :
    ∃ κ : LB.Gen (LB.LinComb D.toPre.P.L ψ ε), Normd κ ∧
      ∀ (e : ℕ) (Z : Scheme.{0}) (x : Z ⟶ (thickObj R I e G).left) (z : Z) (N) (J), Good U.LG.L z N →
        Good D.toPre.P.L z J → val κ (x ≫ (U.gt e).pG.left) z J = val β (x ≫ (fstG I e G).left) z N *
          ∏ k, wVal U e z J N (x ≫ ((Over.pullback (thick R I e)).map (a k)).left) ^ ε k := by sorry
