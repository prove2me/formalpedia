-- Prove2me | Theorems.hex_c5.hex_e1.Thm_GlobalTheory_CompanionTheory_EpsteinTensorBound_lrow_apply
-- name    : GlobalTheory.CompanionTheory.EpsteinTensorBound.lrow_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:14:07.535619+00:00
-- url     : https://prove2.me/theorems/c5e11176-772d-58d0-8a45-8a70d3951b5b
-- title:
--   Epstein Tensor Bound: lrow apply
-- statement:
--   The Epstein Tensor Bound construction uses the lrow apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EpsteinSeriesAbsoluteConvergence.lean#L19-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EpsteinSeriesAbsoluteConvergence.lean#L19-L21

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_ce.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EpsteinSeriesAbsoluteConvergence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
set_option synthInstance.maxSize 1000
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GL2Classical (realEmb realPart Gamma0Level archLift)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap Classical nonZeroDivisors
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EpsteinTensorBound
open Ad3.R GroundTheory.Automorphic.Adele2 IdeleGroup

theorem GlobalTheory.CompanionTheory.EpsteinTensorBound.lrow_apply (z : Jd) (κ : G2) (j : Fin 2) :
    lrow z κ j = (z : 𝔸[ℚ]) * (κ : Matrix (Fin 2) (Fin 2) 𝔸[ℚ]) 1 j := by sorry
