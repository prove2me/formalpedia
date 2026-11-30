-- Prove2me | Theorems.hex_6f.hex_3e.Thm_GlobalTheory_FrameHol_isHolTo_precomp
-- name    : GlobalTheory.FrameHol.isHolTo_precomp
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:11:40.824463+00:00
-- url     : https://prove2.me/theorems/6f3e830a-5f61-41af-bff1-dcf5cf04a410
-- title:
--   Frame Hol: is Hol To precomp
-- statement:
--   The Frame Hol construction uses the is Hol To precomp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/IsHolToPrecomp.lean#L12-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/IsHolToPrecomp.lean#L12-L29

import Mathlib
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_b0.hex_49.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_Signature
import Definitions.hex_5e.hex_49.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_HermFormConjDiag
import Definitions.hex_6e.hex_60.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_DetOfTriangular
import Definitions.hex_9c.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsHolToPrecomp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.FrameHol

theorem GlobalTheory.FrameHol.isHolTo_precomp {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W]
    [NormedSpace ℂ W] {X : Scheme.{0}} {B : Set V} {y : V → (Sp ℂ ⟶ X)} (h : IsHolTo B y) {C : Set W}
    (hC : IsOpen C) {β : W → V} (hβ : DifferentiableOn ℂ β C) (hm : Set.MapsTo β C B) :
    IsHolTo C (fun w => y (β w)) := by sorry
