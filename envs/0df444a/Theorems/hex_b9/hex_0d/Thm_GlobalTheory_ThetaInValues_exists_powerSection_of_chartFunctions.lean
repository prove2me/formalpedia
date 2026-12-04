-- Prove2me | Theorems.hex_b9.hex_0d.Thm_GlobalTheory_ThetaInValues_exists_powerSection_of_chartFunctions
-- name    : GlobalTheory.ThetaInValues.exists_powerSection_of_chartFunctions
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T20:31:58.241896+00:00
-- url     : https://prove2.me/theorems/b90d6ff3-5b14-5f8b-9331-7dc802a44fa3
-- title:
--   Theta In Values: exists power Section of chart Functions
-- statement:
--   The Theta In Values construction uses the exists power Section of chart Functions property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsPowerSectionOfChartFunctions.lean#L19-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsPowerSectionOfChartFunctions.lean#L19-L27

import Mathlib
import Definitions.hex_fb.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CharZeroOfIsPrimitiveRoot
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_1d.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaPtEqUnitMulTh
import Definitions.hex_13.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_MulqLawsStatement
import Definitions.hex_38.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsThetaPtOverOfSubsingleton
import Definitions.hex_51.hex_10.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsEquivOfIsPushout
import Definitions.hex_d8.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPowerSectionOfChartFunctions
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
noncomputable section
open GlobalTheory GlobalTheory.ThetaInValues

theorem GlobalTheory.ThetaInValues.exists_powerSection_of_chartFunctions {X : Scheme.{0}} {L : LB X} (u : LB.Sec L) : ∃ u' : H0 L 1, ∀ (Z : Scheme.{0}) (r : Z ⟶ X) (z : Z)
    (k : L.ι), r z ∈ L.U k → gs r z _ (u'.f fun _ => k) = gs r z _ (u.f k) := by sorry
