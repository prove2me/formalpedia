-- Prove2me | Theorems.hex_8b.hex_07.Thm_GlobalTheory_LBFrameEx_isFrame
-- name    : GlobalTheory.LBFrameEx.isFrame
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:10:11.060211+00:00
-- url     : https://prove2.me/theorems/8b07bb58-253c-5b18-b3eb-2a9812eddfe0
-- title:
--   LBFrame Ex: is Frame
-- statement:
--   The LBFrame Ex construction uses the is Frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLineBundleFrameThinAffineBasis.lean#L68-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLineBundleFrameThinAffineBasis.lean#L68-L76

import Mathlib
import Definitions.hex_e5.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasOpens
import Definitions.hex_db.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineBundleFrameThinAffineBasis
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
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LBFrameEx
variable {X : Scheme.{0}}

theorem GlobalTheory.LBFrameEx.isFrame (L : LB X) (hL : L.IsLB) : IsFrame L (opOf (opF L)) (opOf_le (opF L)) (unit L) := by sorry
