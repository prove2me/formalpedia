-- Prove2me | Theorems.hex_7e.hex_b9.Thm_GlobalTheory_nuGe_iff_of_isActOf_of_qkToAkU
-- name    : GlobalTheory.nuGe_iff_of_isActOf_of_qkToAkU
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T09:42:48.59715+00:00
-- url     : https://prove2.me/theorems/7eb9ed82-f18f-518b-958b-1664ed6921c7
-- title:
--   Global Theory: nu Ge iff of is Act Of of qk To Ak U
-- statement:
--   The Global Theory construction uses the nu Ge iff of is Act Of of qk To Ak U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/NuGeIffOfIsActOfOfQkToAkU.lean#L20-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/NuGeIffOfIsActOfOfQkToAkU.lean#L20-L60

import Mathlib
import Definitions.hex_d4.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsPullOne
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_46.hex_50.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdFam
import Definitions.hex_1a.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TWMain
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_46.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_QuadraticAlgebraValuation
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_5e.hex_7e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PeriodicValuation
import Definitions.hex_9d.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ThetaGrpActIterateEqOfPowEqOne
import Definitions.hex_65.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SpanEqTopOfFunctionals
import Definitions.hex_ce.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_NuGeIffOfIsActOfOfQkToAkU
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
open GlobalTheory

theorem GlobalTheory.nuGe_iff_of_isActOf_of_qkToAkU : Laws → TWStatement → ∀ (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] (ϖ : V), Irreducible ϖ → ∀ (D : DegData V (maximalIdeal V)) (A : PolAV (Spec (CommRingCat.of (FractionRing V)))) (G : Over (Spec (CommRingCat.of V))) [GrpObj G] [IsCommMonObj G] (U : Unif (maximalIdeal V) D A G), Geo.Tor.ExpBijF U.toUnifPre → ∀ (Q : D.toPre.X → ℤ), QForm.IsQ D.toPre ϖ Q → ∀ (F : Type) [Field F] [Algebra (FractionRing V) F] (v : AddValuation F (WithTop ℚ)), ValOver ϖ F v → ∀ (k : ℕ), 1 ≤ k → ∀ (w : LB.Iso (A.L.pull U.gen.hom.left) (U.LG.L.pull (pullback.fst G.hom (jK V)))), w.IsGen → ∀ (θ : ThetaGrp A.A A.L (k : ℤ) (TFK (R := V) F)) (p : QkPt D.toPre F k), QkToAkU U.toUnifPre F k p θ.pt → ∀ (n : ℕ), 1 ≤ n → θ.pt ^ n = 1 → LB.Gen.Corr A.L _ _ _ _ (Out.powGen A.A A.L (k : ℤ) θ n) (LB.oneGen A.L) → ∀ (t t' : LB.Sec (LPow A.A A.L (k : ℤ) (TFK (R := V) F))) (s s' : Fam D.toPre F k), U.ExpandsF F k w t s → U.ExpandsF F k w t' s' → IsActOf A.A A.L (k : ℤ) θ t t' → ∀ r : ℚ, NuGe D Q F v k s r ↔ NuGe D Q F v k s' r := by sorry
