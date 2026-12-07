-- Prove2me | Theorems.hex_c4.hex_84.Thm_GlobalTheory_CompanionTheory_EpsteinTensorBound_norm_le_two_mul_infPart
-- name    : GlobalTheory.CompanionTheory.EpsteinTensorBound.norm_le_two_mul_infPart
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:14:06.712496+00:00
-- url     : https://prove2.me/theorems/c4841b71-a892-5d27-b19c-73608cacee1f
-- title:
--   Epstein Tensor Bound: norm le two mul inf Part
-- statement:
--   The Epstein Tensor Bound construction uses the norm le two mul inf Part property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EpsteinSeriesAbsoluteConvergence.lean#L44-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EpsteinSeriesAbsoluteConvergence.lean#L44-L58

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

theorem GlobalTheory.CompanionTheory.EpsteinTensorBound.norm_le_two_mul_infPart (z : Jd) {κ : G2} (hκ : κ ∈ (maxCompact : Subgroup G2)) :
    ‖((toInfinite ℚ z : (InfiniteAdeleRing ℚ)ˣ) : InfiniteAdeleRing ℚ) default‖ ≤
      2 * ‖Adele2.infPart (lrow z κ)‖ := by sorry
