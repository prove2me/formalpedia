-- Prove2me | Theorems.hex_58.hex_1e.Thm_GlobalTheory_AV_AbVar_isIso_hom_of_dim_eq_zero
-- name    : GlobalTheory.AV.AbVar.isIso_hom_of_dim_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T11:46:35.609083+00:00
-- url     : https://prove2.me/theorems/581e8f05-cc2a-5f17-a2c9-f2dbb30818bc
-- title:
--   Ab Var: is Iso hom of dim eq zero
-- statement:
--   The Ab Var construction uses the is Iso hom of dim eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqZeroOfDimEqZero.lean#L15-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqZeroOfDimEqZero.lean#L15-L34

import Mathlib
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_1a.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianVarietyIsIntegralNoetherianCompact
import Definitions.hex_d5.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueDescendOfTorsionInvariant
import Definitions.hex_54.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfDimEqZero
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
set_option autoImplicit false
open GlobalTheory GlobalTheory.AV GlobalTheory.AV.AbVar

theorem GlobalTheory.AV.AbVar.isIso_hom_of_dim_eq_zero {K : Type} [Field K] (A : AbVar K) (h : A.dim = 0) : IsIso A.X.hom := by sorry
