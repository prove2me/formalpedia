-- Prove2me | Theorems.hex_c9.hex_d8.Thm_GlobalTheory_LKGeo_MultScale_isIntAf_zero
-- name    : GlobalTheory.LKGeo.MultScale.isIntAf_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T07:50:24.121238+00:00
-- url     : https://prove2.me/theorems/c9d802be-afa8-5b79-b9ea-0bf3ab943455
-- title:
--   Mult Scale: is Int Af zero
-- statement:
--   The Mult Scale construction uses the is Int Af zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIntAfIntCast.lean#L41-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIntAfIntCast.lean#L41-L41

import Mathlib
import Definitions.hex_60.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDivPlace
import Definitions.hex_1c.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntAfIntCast
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AV GlobalTheory.AV.AbVar GlobalTheory.PDivGroup GlobalTheory.Dieu GlobalTheory.UPel.HT GlobalTheory.LKTrip GlobalTheory.LKMid GlobalTheory.LKGeo GlobalTheory.LKRes
open ReciprocityTheory.DiscreteGroups.LocalClassField
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LKGeo GlobalTheory.LKGeo.MultScale
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.LKGeo.MultScale.isIntAf_zero : IsIntAf (0 : AfP p) := by sorry
