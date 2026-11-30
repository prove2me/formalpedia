-- Prove2me | Theorems.hex_66.hex_a8.Thm_GlobalTheory_CM_Test_existsUnique_isCoord
-- name    : GlobalTheory.CM.Test.existsUnique_isCoord
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:20:37.869286+00:00
-- url     : https://prove2.me/theorems/66a899e8-3e3a-483b-b9f0-c8872463bab9
-- title:
--   Test: exists Unique is Coord
-- statement:
--   The Test construction uses the exists Unique is Coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/CMLattices/CmHostBarHalfIntegerGenerator.lean#L125-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/CMLattices/CmHostBarHalfIntegerGenerator.lean#L125-L144

import Mathlib
import Definitions.hex_24.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IsDiffOf
import Definitions.hex_b2.hex_22.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_ExistsIsAddFundamentalDomain
import Definitions.hex_43.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_CmHostBarHalfIntegerGenerator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
noncomputable section
open GlobalTheory GlobalTheory.CM GlobalTheory.CM.Test
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {D : Datum H} {ε : ℤˣ} {h : D.La → D.La → OK H}
variable {K : Type} [Field K] [NumberField K]

theorem GlobalTheory.CM.Test.existsUnique_isCoord {P : Out.PolAV (Sp (𝓞 K))} (F : GenFib P) {u : epsR (𝓞 K) ⟶ P.A} (hu : IsTangent u) :
    ∃! c, F.IsCoord u c := by sorry
