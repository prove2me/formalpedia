-- Prove2me | Theorems.hex_a3.hex_37.Thm_GlobalTheory_Poinc_Sep_spMap_subtype_cancel
-- name    : GlobalTheory.Poinc.Sep.spMap_subtype_cancel
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T22:03:20.238493+00:00
-- url     : https://prove2.me/theorems/a33745ef-13d2-5859-b8d9-0a8adbaa41bd
-- title:
--   Sep: sp Map subtype cancel
-- statement:
--   The Sep construction uses the sp Map subtype cancel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValMemOfCorrPull.lean#L58-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValMemOfCorrPull.lean#L58-L65

import Mathlib
import Definitions.hex_48.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FromBase
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_09.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_SectionArithmetic
import Definitions.hex_b1.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SharpTorsionDefOver
import Definitions.hex_82.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValMemOfCorrPull
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.Sep
attribute [local instance] Over.cartesianMonoidalCategory
open MonoidalCategory CartesianMonoidalCategory
variable {K : Type} [Field K] (k₀ : Subfield K)

theorem GlobalTheory.Poinc.Sep.spMap_subtype_cancel {R : Type} [CommRing R] {a b : Sp k₀ ⟶ Sp R}
    (h : spMap k₀.subtype ≫ a = spMap k₀.subtype ≫ b) : a = b := by sorry
