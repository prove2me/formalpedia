-- Prove2me | Theorems.hex_c7.hex_23.Thm_GlobalTheory_CompanionTheory_RSUnfold_map_scale
-- name    : GlobalTheory.CompanionTheory.RSUnfold.map_scale
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:15:32.391344+00:00
-- url     : https://prove2.me/theorems/c723d1b2-d45e-5d9a-a99a-316cb3d93df0
-- title:
--   RSUnfold: map scale
-- statement:
--   The RSUnfold construction uses the map scale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnfoldingMirabolicCosetsStatement.lean#L258-L262
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnfoldingMirabolicCosetsStatement.lean#L258-L262

import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_96.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnfoldingMirabolicCosetsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt restrictedTensor2 godementSection archSection partialLFunction modPow)
open GroundTheory.Automorphic.GL2Classical (realEmb realPart Gamma0Level archLift)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap Classical
open Ad3 Ad3.R
open scoped Pointwise
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSUnfold

theorem GlobalTheory.CompanionTheory.RSUnfold.map_scale (α : ℚˣ) : MeasurePreserving (fun x : 𝔸[ℚ] => pri α • x) (adeleMeasure ℚ) (adeleMeasure ℚ) := by sorry
