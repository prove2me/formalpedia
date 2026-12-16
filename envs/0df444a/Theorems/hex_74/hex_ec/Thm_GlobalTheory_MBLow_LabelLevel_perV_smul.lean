-- Prove2me | Theorems.hex_74.hex_ec.Thm_GlobalTheory_MBLow_LabelLevel_perV_smul
-- name    : GlobalTheory.MBLow.LabelLevel.perV_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T20:27:42.232087+00:00
-- url     : https://prove2.me/theorems/74eca636-2672-5388-ab9a-322baf5f04f2
-- title:
--   Label Level: per V smul
-- statement:
--   The Label Level construction uses the per V smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLevelOfLabels.lean#L25-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLevelOfLabels.lean#L25-L28

import Mathlib
import Definitions.hex_8c.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ImHermFormPer
import Definitions.hex_c4.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAbelianFibreIsoOfMatchedTorsionTheta
import Definitions.hex_b4.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NonemptyLevelOfIsAlgClosed
import Definitions.hex_42.hex_89.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPolAVSectionInverseImage
import Definitions.hex_56.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToricPeriodBlockIsSymm
import Definitions.hex_06.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffTopMonEqZero
import Definitions.hex_7a.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLevelOfLabels
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory GlobalTheory.LieHt GlobalTheory.Cartier GlobalTheory.ThetaOnto GlobalTheory.MBModel GlobalTheory.KeyCl GlobalTheory.Ex GlobalTheory.MBLow GlobalTheory.SecJet
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.MBLow.Cl Matrix
noncomputable section
open GlobalTheory GlobalTheory.MBLow GlobalTheory.MBLow.LabelLevel

theorem GlobalTheory.MBLow.LabelLevel.perV_smul {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (k : ℕ) (M N : Fin g → ℤ) :
    perV τ ((k : ℤ) • M) ((k : ℤ) • N) = (k : ℂ) • perV τ M N := by sorry
