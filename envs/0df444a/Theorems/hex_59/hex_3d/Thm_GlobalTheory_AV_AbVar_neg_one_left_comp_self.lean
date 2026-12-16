-- Prove2me | Theorems.hex_59.hex_3d.Thm_GlobalTheory_AV_AbVar_neg_one_left_comp_self
-- name    : GlobalTheory.AV.AbVar.neg_one_left_comp_self
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-14T05:59:05.394487+00:00
-- url     : https://prove2.me/theorems/593d5e44-f371-5ba4-968c-10a9c53ff292
-- title:
--   Ab Var: neg one left comp self
-- statement:
--   The Ab Var construction uses the neg one left comp self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NegOneLeftCompSelf.lean#L14-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NegOneLeftCompSelf.lean#L14-L19

import Mathlib
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_92.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianVarietyExistsAmpleClassStatement
import Definitions.hex_42.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAbelianVarietyAmpleClassAddStatement
import Definitions.hex_5b.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAbelianVarietyAmpleClassPullbackOfIsFiniteStatement
import Definitions.hex_88.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NegOneLeftCompSelf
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
open GlobalTheory GlobalTheory.AV GlobalTheory.AV.AbVar

theorem GlobalTheory.AV.AbVar.neg_one_left_comp_self {K : Type} [Field K] (A : AbVar K) :
    (Hom.hom (-(𝟙 A))).left ≫ (Hom.hom (-(𝟙 A))).left = 𝟙 A.X.left := by sorry
