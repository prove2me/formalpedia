-- Prove2me | Theorems.hex_8b.hex_f8.Thm_P2M_GlobalTheory_HomFixMatCond_gs_pow__b2fdb9baa7b6
-- name    : P2M_GlobalTheory_HomFixMatCond_gs_pow__b2fdb9baa7b6
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:11:21.233184+00:00
-- url     : https://prove2.me/theorems/8bf80274-9c7f-5e4d-a61c-34c045a60ec6
-- title:
--   P2 M Global Theory Hom Fix Mat Cond gs pow  b2fdb9baa7b6: P2 M Global Theory Hom Fix Mat Cond gs pow  b2fdb9baa7b6
-- statement:
--   The P2 M Global Theory Hom Fix Mat Cond gs pow  b2fdb9baa7b6 construction uses the P2 M Global Theory Hom Fix Mat Cond gs pow  b2fdb9baa7b6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TestHomMatrixGeneratesNormalised.lean#L41-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TestHomMatrixGeneratesNormalised.lean#L41-L43

import Mathlib
import Definitions.hex_c8.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordComp
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_03.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TestHomMatrixGeneratesNormalised
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.EndLoc
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Out
open GlobalTheory.HomFixMat GlobalTheory.HomFixUniv
noncomputable section
open GlobalTheory GlobalTheory.HomFixMatCond

theorem P2M_GlobalTheory_HomFixMatCond_gs_pow__b2fdb9baa7b6 {X Y : Scheme.{0}} (f : Y ⟶ X) (y : Y) (U : X.Opens) (h : f y ∈ U) (a : Γ(X, U)) (n : ℕ) :
    gs f y U (a ^ n) = gs f y U a ^ n := by sorry

alias «GlobalTheory».«HomFixMatCond».«gs_pow'» := P2M_GlobalTheory_HomFixMatCond_gs_pow__b2fdb9baa7b6
