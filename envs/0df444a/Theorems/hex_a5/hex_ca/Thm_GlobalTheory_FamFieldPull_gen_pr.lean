-- Prove2me | Theorems.hex_a5.hex_ca.Thm_GlobalTheory_FamFieldPull_gen_pr
-- name    : GlobalTheory.FamFieldPull.gen_pr
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T08:59:58.199428+00:00
-- url     : https://prove2.me/theorems/a5ca286b-e26e-5f92-ab0d-ba4721307c54
-- title:
--   Fam Field Pull: gen pr
-- statement:
--   The Fam Field Pull construction uses the gen pr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ExistsFamFieldPull.lean#L209-L234
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ExistsFamFieldPull.lean#L209-L234

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_c2.hex_64.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueSecPull
import Definitions.hex_ed.hex_91.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsBoxPullGen
import Definitions.hex_d6.hex_33.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFamFieldPull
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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.FamFieldPull
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {R R' : Type} [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R'] {φ : R →+* R'} {D : DegPre R}
  {D' : DegPre R'} (hD : IsPullDeg φ D D') (F : Type) [Field F] [Algebra (FractionRing R) F]
  [Algebra (FractionRing R') F]
variable (hT : (TF (R := R') F).hom ≫ specOf φ = (TF (R := R) F).hom)
  {Θ : (DegPre.BF D' F).left ⟶ (DegPre.BF D F).left}
  (h₁ : Θ ≫ (fst (TF (R := R) F) D.P.A).left = (fst (TF (R := R') F) D'.P.A).left)
  (h₂ : Θ ≫ (DegPre.prB D F).left = (DegPre.prB D' F).left ≫ prA hD)
include hT h₁ h₂

theorem GlobalTheory.FamFieldPull.gen_pr (hG : GlobalFnsSt) (k : ℕ) (α mu : D'.X)
    (u' : LB.Gen (LB.LinComb D'.P.L (DegPre.deltaφ D' F k α mu) (DegPre.deltaε k))) (hu' : u'.IsGen)
    (hc' : LB.Gen.Corr D'.P.L _ _ _ _ (LB.pullGen D'.P.L _ _ u' (DegPre.zF D' F).left) (DegPre.famMult D' F k mu α))
    (u : LB.Gen (LB.LinComb D.P.L (DegPre.deltaφ D F k (hD.xe α) (hD.xe mu)) (DegPre.deltaε k)))
    (hu : u.IsGen)
    (hc : LB.Gen.Corr D.P.L _ _ _ _ (LB.pullGen D.P.L _ _ u (DegPre.zF D F).left)
      (DegPre.famMult D F k (hD.xe mu) (hD.xe α)))
    {Z : Scheme.{0}} (q : Z ⟶ (DegPre.BF D' F).left) (y : Z) {J J'} (hJ : Good D.P.L y J) (hJ' : Good D'.P.L y J') :
    val u (q ≫ Θ) y J =
      (∏ a, wGerm hD.w y J J' (q ≫ DegPre.deltaφ D' F k α mu a) ^ DegPre.deltaε k a) * val u' q y J' := by sorry
