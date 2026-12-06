-- Prove2me | Theorems.hex_be.hex_13.Thm_GlobalTheory_Selfsq_selfInter_of_cls_eq_nsmul
-- name    : GlobalTheory.Selfsq.selfInter_of_cls_eq_nsmul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T19:03:51.599357+00:00
-- url     : https://prove2.me/theorems/be136158-4c28-5441-9e90-5180d4d8e621
-- title:
--   Selfsq: self Inter of cls eq nsmul
-- statement:
--   The Selfsq construction uses the self Inter of cls eq nsmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntersectionNumberScalesPicMultiple.lean#L12-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntersectionNumberScalesPicMultiple.lean#L12-L32

import Mathlib
import Definitions.hex_e2.hex_34.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_GenericFiniteMaps
import Definitions.hex_e8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntersectionNumberScalesPicMultiple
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
open GlobalTheory GlobalTheory.Selfsq

theorem GlobalTheory.Selfsq.selfInter_of_cls_eq_nsmul : ∀ (k : Type) [Field k] (T : Scheme.{0}) [Algebra k Γ(T, ⊤)], IsProjSurface k T → ∀ (L M : LB T) (hL : L.IsLB) (hM : M.IsLB) (n : ℕ), GlobalTheory.CechPic.cls M hM = n • GlobalTheory.CechPic.cls L hL → GlobalTheory.interNum k (structureModule T) ![M, M] = (n : ℤ) ^ 2 * GlobalTheory.interNum k (structureModule T) ![L, L] := by sorry
