-- Prove2me | Theorems.hex_66.hex_69.Thm_GlobalTheory_CompanionTheory_RSUnfold_unipotent_mul_unipotent_add
-- name    : GlobalTheory.CompanionTheory.RSUnfold.unipotent_mul_unipotent_add
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:15:10.22142+00:00
-- url     : https://prove2.me/theorems/66693b21-0ed7-5985-ad0f-138a0e7a5a8f
-- title:
--   RSUnfold: unipotent mul unipotent add
-- statement:
--   The RSUnfold construction uses the unipotent mul unipotent add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnfoldingMirabolicCosetsStatement.lean#L20-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnfoldingMirabolicCosetsStatement.lean#L20-L23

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
variable {R : Type*} [CommRing R]

theorem GlobalTheory.CompanionTheory.RSUnfold.unipotent_mul_unipotent_add (x y : R) : uni2 x * uni2 y = uni2 (x + y) := by sorry
