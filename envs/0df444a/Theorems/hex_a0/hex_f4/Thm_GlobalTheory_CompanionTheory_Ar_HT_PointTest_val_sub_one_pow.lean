-- Prove2me | Theorems.hex_a0.hex_f4.Thm_GlobalTheory_CompanionTheory_Ar_HT_PointTest_val_sub_one_pow
-- name    : GlobalTheory.CompanionTheory.Ar.HT.PointTest.val_sub_one_pow
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T09:26:05.715255+00:00
-- url     : https://prove2.me/theorems/a0f44028-954a-5372-8670-209878d06e79
-- title:
--   Point Test: val sub one pow
-- statement:
--   The Point Test construction uses the val sub one pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Statements/GeometryStatements/IsPolLatticePlane.lean#L68-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Statements/GeometryStatements/IsPolLatticePlane.lean#L68-L88

import Mathlib
import Definitions.hex_c1.hex_ee.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_OmStable
import Definitions.hex_47.hex_95.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_NonemptyLinearEquivOfPiFinPowFinite
import Definitions.hex_89.hex_ab.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Algebra__FarguesHodgeTate_f90cb4c2f3d1a659
import Definitions.hex_e2.hex_8d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_AbelianSchemeQuotients_IsAbelianScheme
import Definitions.hex_ad.hex_a8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_IsPolLatticePlane
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HT
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct NumberField
open GlobalTheory.CompanionTheory.Ar.BT ReciprocityTheory.ChartRestriction.G.Semi
open GlobalTheory.CompanionTheory.Ar.HT.PointTest
variable {C O : Type} [Field C] [CommRing O] [Algebra O C] {v : Valuation C NNReal} {p : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.HT.PointTest.val_sub_one_pow [hp : Fact p.Prime] {ζ : C} (hζ : IsPrimitiveRoot ζ p) : v (ζ - 1) ^ (p - 1) = v (p : C) := by sorry
