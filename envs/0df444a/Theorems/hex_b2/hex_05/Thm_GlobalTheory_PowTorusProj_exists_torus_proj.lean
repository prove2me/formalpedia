-- Prove2me | Theorems.hex_b2.hex_05.Thm_GlobalTheory_PowTorusProj_exists_torus_proj
-- name    : GlobalTheory.PowTorusProj.exists_torus_proj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T20:31:45.536347+00:00
-- url     : https://prove2.me/theorems/b2053a8f-d105-579b-bf53-eb4f9e7b3a64
-- title:
--   Pow Torus Proj: exists torus proj
-- statement:
--   The Pow Torus Proj construction uses the exists torus proj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ExistsTorusProj.lean#L61-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ExistsTorusProj.lean#L61-L72

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_4d.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifPowOf3
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_e4.hex_be.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ProductUniformizationTorusIsPower
import Definitions.hex_b5.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsTorusProj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PowTorusProj
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.PowTorus

theorem GlobalTheory.PowTorusProj.exists_torus_proj : ∀ (R : Type) [CommRing R] [IsDomain R] (I : Ideal R) (j : ℕ) (D D' : DegData R I) (A A' : PolAV (Spec (CommRingCat.of (FractionRing R)))) (G G' : Over (Spec (CommRingCat.of R))) [GrpObj G] [IsCommMonObj G] [GrpObj G'] [IsCommMonObj G'] (pD : IsPowDeg D'.toPre D.toPre j) (pA : IsPowPolAV A' A j) (pG : IsPowGrp G' G j) (U' : Unif I D' A' G') (U : Unif I D A G) (_ : UnifPowOf2 pD pA pG U' U) (e : ℕ) (s : Fin j), ∃ t : splitTorus (Spec (CommRingCat.of (R ⧸ I ^ (e + 1)))) D'.toPre.X ⟶ splitTorus (Spec (CommRingCat.of (R ⧸ I ^ (e + 1)))) D.toPre.X, (U'.gt e).i ≫ (Over.pullback (thick R I e)).map (pG.pr s) = t ≫ (U.gt e).i ∧ ∀ χ : D.toPre.X, t.left.appTop.hom (charUnit _ D.toPre.X χ).val = (charUnit _ D'.toPre.X (pD.xe.symm (Pi.single s χ))).val := by sorry
