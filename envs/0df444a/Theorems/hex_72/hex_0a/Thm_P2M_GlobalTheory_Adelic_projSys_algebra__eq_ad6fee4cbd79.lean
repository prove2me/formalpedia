-- Prove2me | Theorems.hex_72.hex_0a.Thm_P2M_GlobalTheory_Adelic_projSys_algebra__eq_ad6fee4cbd79
-- name    : P2M_GlobalTheory_Adelic_projSys_algebra__eq_ad6fee4cbd79
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T08:15:04.863929+00:00
-- url     : https://prove2.me/theorems/720ad2c0-a131-5717-b1de-e776e7f4f41f
-- title:
--   P2 M Global Theory Adelic proj Sys algebra  eq ad6fee4cbd79: P2 M Global Theory Adelic proj Sys algebra  eq ad6fee4cbd79
-- statement:
--   The P2 M Global Theory Adelic proj Sys algebra  eq ad6fee4cbd79 construction uses the P2 M Global Theory Adelic proj Sys algebra  eq ad6fee4cbd79 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/SmoothOfRelativeDimensionPspace.lean#L70-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/SmoothOfRelativeDimensionPspace.lean#L70-L71

import Mathlib
import Definitions.hex_0e.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemSubPtsCutBaseChangeIff
import Definitions.hex_70.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_LocusEqTopOfDualPow
import Definitions.hex_7b.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsIsoGrCechMapPolyToGamma
import Definitions.hex_72.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SmoothOfRelativeDimensionPspace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Adelic
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.Points GlobalTheory.Twist GlobalTheory.ProjSpace
attribute [local instance] MvPolynomial.gradedAlgebra
variable (k : Type) [Field k] (M : ℕ)
open GlobalTheory.Adelic.projSys

theorem P2M_GlobalTheory_Adelic_projSys_algebra__eq_ad6fee4cbd79 : (projSys k M).algebraΓ = algebraSections k M ⊤ := by sorry

alias «GlobalTheory».«Adelic».«projSys».«algebraΓ_eq» := P2M_GlobalTheory_Adelic_projSys_algebra__eq_ad6fee4cbd79
