-- Prove2me | Theorems.hex_73.hex_4e.Thm_GlobalTheory_exists_pelUnif_pow
-- name    : GlobalTheory.exists_pelUnif_pow
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T20:37:35.497168+00:00
-- url     : https://prove2.me/theorems/734ed892-b199-570a-a98d-28addb57a68c
-- title:
--   Global Theory: exists pel Unif pow
-- statement:
--   The Global Theory construction uses the exists pel Unif pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/IsSymmetricOfSymmetryGenerator.lean#L80-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/IsSymmetricOfSymmetryGenerator.lean#L80-L116

import Mathlib
import Definitions.hex_9d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_NonemptyTorusExtensionOfIsPowGrp
import Definitions.hex_fb.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsPowAct
import Definitions.hex_9d.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_LbIsoCubePow
import Definitions.hex_ed.hex_22.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_LbIsoLinComb
import Definitions.hex_f5.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_RosatiAdjPow
import Definitions.hex_ce.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_PowDegDiagonalAction
import Definitions.hex_c5.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_PsiWeightZeroProduct
import Definitions.hex_b1.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_PowPullbackHomExt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_d4.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsPullOne
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_46.hex_50.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdFam
import Definitions.hex_1a.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TWMain
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_46.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_QuadraticAlgebraValuation
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_cd.hex_12.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IsSymmetricOfSymmetryGenerator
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

theorem GlobalTheory.exists_pelUnif_pow : GlobalFnsSt → ∀ (R : Type) [CommRing R] [IsDomain R] (I : Ideal R) (E : Type) [Field E] [NumberField E] [NumberField.IsCMField E] (H : Geo.Tor.Host E) (t : Geo.Tor.SAB H (Spec (CommRingCat.of R))) (P : Geo.Tor.PELUnif I t) (j : ℕ), UnifPowSt3 (I := I) → (∃ D' : DegData R I, Nonempty (IsPowDeg D'.toPre P.D.toPre j)) → (∃ A' : PolAV (Spec (CommRingCat.of (FractionRing R))), Nonempty (IsPowPolAV A' P.A j)) → ∃ (t' : Geo.Tor.SAB H (Spec (CommRingCat.of R))) (P' : Geo.Tor.PELUnif I t') (pG : IsPowGrp t'.G t.G j) (pD : IsPowDeg P'.D.toPre P.D.toPre j) (pA : IsPowPolAV P'.A P.A j), Nonempty (UnifPowOf3 pD pA pG P'.U P.U) ∧ (∀ a i, t'.act.act a ≫ pG.pr i = pG.pr i ≫ t.act.act a) ∧ ∀ (a : NumberField.RingOfIntegers E) (x : P'.D.toPre.X), pD.xe (a • x) = a • pD.xe x := by sorry
