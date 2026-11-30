-- Prove2me | Theorems.hex_b1.hex_45.Thm_GlobalTheory_ZH_ClassWeight_appTop_fn
-- name    : GlobalTheory.ZH.ClassWeight.appTop_fn
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:24:58.190135+00:00
-- url     : https://prove2.me/theorems/b1452c85-7018-5d0a-89c4-cdc6fbe5fdf3
-- title:
--   Class Weight: app Top fn
-- statement:
--   The Class Weight construction uses the app Top fn property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsSymmetricLiftActionGeometricFibre.lean#L88-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsSymmetricLiftActionGeometricFibre.lean#L88-L91

import Mathlib
import Definitions.hex_8d.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_KfBijective
import Definitions.hex_77.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSymmetricLiftActionGeometricFibre
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH Classical
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
open GlobalTheory.UT GlobalTheory.ZH.ClassWeight
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.ClassWeight

theorem GlobalTheory.ZH.ClassWeight.appTop_fn {R : Type} [CommRing R] (V : Type) [CommRing V] [IsDomain V] (F : Type) [Field F]
    [Algebra (FractionRing V) F] (y : R →+* F) (c : R) :
    (show (TFK (R := V) F).left ⟶ (baseOver (Sp R)).left from spMap y).appTop.hom (fn c) = kf V F (y c) := by sorry
