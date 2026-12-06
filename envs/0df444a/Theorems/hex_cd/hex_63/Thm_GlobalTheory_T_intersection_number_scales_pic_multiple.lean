-- Prove2me | Theorems.hex_cd.hex_63.Thm_GlobalTheory_T_intersection_number_scales_pic_multiple
-- name    : GlobalTheory.T.intersection_number_scales_pic_multiple
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-05T19:11:17.170007+00:00
-- url     : https://prove2.me/theorems/cd637b3b-1c6f-5029-a95f-ac4b81ea52f1
-- title:
--   T: intersection number scales pic multiple
-- statement:
--   The T construction uses the intersection number scales pic multiple property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntersectionNumberScalesPicMultipleStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntersectionNumberScalesPicMultipleStatement.lean#L12-L13

import Mathlib
import Definitions.hex_e8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntersectionNumberScalesPicMultiple
import Mathlib
import Definitions.hex_e2.hex_34.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_GenericFiniteMaps
import Definitions.hex_22.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntersectionNumberScalesPicMultipleStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.LB (toMod)
open GlobalTheory.VB
open GlobalTheory.IndefiniteRowSideFullHecke.GenericFiniteMaps
open GlobalTheory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.intersection_number_scales_pic_multiple : ∀ (k : Type) [Field k] (T : Scheme.{0}) [Algebra k Γ(T, ⊤)], IsProjSurface k T → ∀ (L M : LB T) (hL : L.IsLB) (hM : M.IsLB) (n : ℕ), GlobalTheory.CechPic.cls M hM = n • GlobalTheory.CechPic.cls L hL → GlobalTheory.interNum k (structureModule T) ![M, M] = (n : ℤ) ^ 2 * GlobalTheory.interNum k (structureModule T) ![L, L] := by sorry
