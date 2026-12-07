-- Prove2me | Theorems.hex_61.hex_be.Thm_GlobalTheory_CompanionTheory_EpsteinTensorBound_mem_ideal_of_row
-- name    : GlobalTheory.CompanionTheory.EpsteinTensorBound.mem_ideal_of_row
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:15:08.579692+00:00
-- url     : https://prove2.me/theorems/61be3352-3869-5319-9b5a-24ff5a003c7a
-- title:
--   Epstein Tensor Bound: mem ideal of row
-- statement:
--   The Epstein Tensor Bound construction uses the mem ideal of row property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EpsteinSeriesAbsoluteConvergence.lean#L95-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EpsteinSeriesAbsoluteConvergence.lean#L95-L117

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

theorem GlobalTheory.CompanionTheory.EpsteinTensorBound.mem_ideal_of_row {L : (FractionalIdeal (𝓞 ℚ)⁰ ℚ)ˣ} (z : Jd) {κ : G2}
    (hκ : κ ∈ (maxCompact : Subgroup G2))
    (h : ∀ j, Adele2.finPart (lrow z κ) j ∈ idealFiniteAdeles L) :
    (z : 𝔸[ℚ]).2 ∈ idealFiniteAdeles L := by sorry
