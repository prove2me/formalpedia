-- Prove2me | Theorems.hex_76.hex_ff.Thm_GlobalTheory_T_abelianVarietyAmpleClass_cechPicardClass_iff_ample
-- name    : GlobalTheory.T.abelianVarietyAmpleClass_cechPicardClass_iff_ample
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T11:35:22.766033+00:00
-- url     : https://prove2.me/theorems/76ff4879-20fd-5204-af49-2541ed70fdce
-- title:
--   T: abelian Variety Ample Class cech Picard Class iff ample
-- statement:
--   The T construction uses the abelian Variety Ample Class cech Picard Class iff ample property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianVarietyAmpleClassCechPicardClassIffAmpleStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianVarietyAmpleClassCechPicardClassIffAmpleStatement.lean#L10-L11

import Mathlib
import Definitions.hex_b0.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianVarietyAmpleClassCechPicardClassIffAmple
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_cf.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianVarietyAmpleClassCechPicardClassIffAmpleStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.abelianVarietyAmpleClass_cechPicardClass_iff_ample : ∀ (K : Type) [Field K] (A : AbVar K) (L : LB A.X.left) (hL : L.IsLB), IsAmpleCls (cls L hL) ↔ IsAmpleLB L := by sorry
