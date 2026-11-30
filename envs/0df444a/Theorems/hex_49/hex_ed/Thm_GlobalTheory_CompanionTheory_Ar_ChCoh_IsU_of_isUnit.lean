-- Prove2me | Theorems.hex_49.hex_ed.Thm_GlobalTheory_CompanionTheory_Ar_ChCoh_IsU_of_isUnit
-- name    : GlobalTheory.CompanionTheory.Ar.ChCoh.IsU.of_isUnit
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:29:45.226283+00:00
-- url     : https://prove2.me/theorems/49ede882-586f-4922-acac-0ba2ddc6ac08
-- title:
--   Is U: of is Unit
-- statement:
--   The Is U construction uses the of is Unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsGenOnChart.lean#L34-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsGenOnChart.lean#L34-L40

import Mathlib
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_c1.hex_70.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ChartUnitBasicOpenStatement
import Definitions.hex_f8.hex_85.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ChartPrimeExistsUniquePointStatement
import Definitions.hex_10.hex_83.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtChartLocalizationStatement
import Definitions.hex_f5.hex_60.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsGenOnChart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar NumberField
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.ChCoh
variable {Ω : Type} [Field Ω] {S : Subring Ω}

theorem GlobalTheory.CompanionTheory.Ar.ChCoh.IsU.of_isUnit {a : S} (h : IsUnit a) : IsU S (a : Ω) := by sorry
