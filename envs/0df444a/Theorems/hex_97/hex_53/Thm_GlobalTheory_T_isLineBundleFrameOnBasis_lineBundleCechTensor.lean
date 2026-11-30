-- Prove2me | Theorems.hex_97.hex_53.Thm_GlobalTheory_T_isLineBundleFrameOnBasis_lineBundleCechTensor
-- name    : GlobalTheory.T.isLineBundleFrameOnBasis_lineBundleCechTensor
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:32:45.278741+00:00
-- url     : https://prove2.me/theorems/97535e0d-1b83-4cd1-94fa-e5bdcaafc450
-- title:
--   T: is Line Bundle Frame On Basis line Bundle Cech Tensor
-- statement:
--   The T construction uses the is Line Bundle Frame On Basis line Bundle Cech Tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsLineBundleFrameOnBasisLineBundleCechTensorStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsLineBundleFrameOnBasisLineBundleCechTensorStatement.lean#L9-L10

import Mathlib
import Definitions.hex_63.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLineBundleFrameOnBasisLineBundleCechTensor
import Definitions.hex_e5.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasOpens
import Definitions.hex_1e.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLineBundleFrameOnBasisLineBundleCechTensorStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.LiftSys GlobalTheory.Obs GlobalTheory.LBObs GlobalTheory.AbLaw GlobalTheory.AbDual GlobalTheory.CechPic
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isLineBundleFrameOnBasis_lineBundleCechTensor : ∀ (X : Scheme.{0}) (C : Type) [Category.{0} C] (V : C → X.Opens) (hV : ∀ ⦃T T' : C⦄, (T ⟶ T') → V T' ≤ V T) (L L' : LB X) (u u' : ∀ (T T' : C) (_ : T ⟶ T'), Γ(X, V T')ˣ), IsFrame L V hV u → IsFrame L' V hV u' → IsFrame (tens L L') V hV fun T T' a ↦ u T T' a * u' T T' a := by sorry
