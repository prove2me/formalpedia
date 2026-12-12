-- Prove2me | Theorems.hex_c5.hex_dd.Thm_GlobalTheory_AV_exists_smoothOfRelativeDimension_of_isAbelianScheme
-- name    : GlobalTheory.AV.exists_smoothOfRelativeDimension_of_isAbelianScheme
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T11:10:53.99345+00:00
-- url     : https://prove2.me/theorems/c5dd8740-ac9c-5c46-919f-4dd785786efb
-- title:
--   AV: exists smooth Of Relative Dimension of is Abelian Scheme
-- statement:
--   The AV construction uses the exists smooth Of Relative Dimension of is Abelian Scheme property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianSchemeFieldSmoothOfRelativeDimensionExist.lean#L11-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianSchemeFieldSmoothOfRelativeDimensionExist.lean#L11-L19

import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_e1.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeFieldSmoothOfRelativeDimensionExist
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.HTLat GlobalTheory.Published.AbVarRed GlobalTheory.CechPic GlobalTheory.AV GlobalTheory.AV.AbVar
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AV

theorem GlobalTheory.AV.exists_smoothOfRelativeDimension_of_isAbelianScheme :
    ∀ (K : Type) [Field K] (X : Over (Sp K)) [GrpObj X], IsAbelianScheme X →
      ∃ g : ℕ, SmoothOfRelativeDimension g X.hom := by sorry
