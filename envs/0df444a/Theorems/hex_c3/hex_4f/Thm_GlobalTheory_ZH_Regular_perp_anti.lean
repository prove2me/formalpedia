-- Prove2me | Theorems.hex_c3.hex_4f.Thm_GlobalTheory_ZH_Regular_perp_anti
-- name    : GlobalTheory.ZH.Regular.perp_anti
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:28:02.212297+00:00
-- url     : https://prove2.me/theorems/c34fb8d2-0bb4-57a9-883c-70bc0edd1f5d
-- title:
--   Regular: perp anti
-- statement:
--   The Regular construction uses the perp anti property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ComparisonFunctionRegular.lean#L36-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ComparisonFunctionRegular.lean#L36-L37

import Mathlib
import Definitions.hex_a6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsReducedCombination
import Definitions.hex_00.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ArithBase
import Definitions.hex_18.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ComparisonFunctionRegular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open GlobalTheory GlobalTheory.ZH
open GlobalTheory.ZH.Regular
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω]

theorem GlobalTheory.ZH.Regular.perp_anti (S : ThetaSys o Ω) {H H' : AddSubgroup S.Gam} (h : H ≤ H') : S.perp H' ≤ S.perp H := by sorry
