-- Prove2me | Theorems.hex_da.hex_07.Thm_GlobalTheory_LKGeo_ModLim_isIntAf_one
-- name    : GlobalTheory.LKGeo.ModLim.isIntAf_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T08:38:48.465032+00:00
-- url     : https://prove2.me/theorems/da07fadf-9182-5e01-baaf-c451ec4f263c
-- title:
--   Mod Lim: is Int Af one
-- statement:
--   The Mod Lim construction uses the is Int Af one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WedgeLineLatticeTrivialMod.lean#L18-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WedgeLineLatticeTrivialMod.lean#L18-L18

import Mathlib
import Definitions.hex_60.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDivPlace
import Definitions.hex_c9.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowEqPowOfModEqSim
import Definitions.hex_d0.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralAdeleLimitCompatibleIntSystemStatement
import Definitions.hex_1e.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactSpaceIntegers
import Definitions.hex_82.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WedgeLineLatticeTrivialMod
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
open scoped TensorProduct
open GlobalTheory GlobalTheory.LKGeo GlobalTheory.LKGeo.ModLim
variable {p : ℕ} [Fact p.Prime]
omit [Fact p.Prime]

theorem GlobalTheory.LKGeo.ModLim.isIntAf_one : IsIntAf (1 : AfP p) := by sorry
