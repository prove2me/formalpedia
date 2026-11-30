-- Prove2me | Theorems.hex_87.hex_98.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_SchurGram_mem_eigSp_iff
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.SchurGram.mem_eigSp_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T09:47:33.093592+00:00
-- url     : https://prove2.me/theorems/8798cf94-80ed-552d-a130-9f8d5ac3b6a3
-- title:
--   Schur Gram: mem eig Sp iff
-- statement:
--   The Schur Gram construction uses the mem eig Sp iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/QuotientFamilyEigenFrame.lean#L19-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/QuotientFamilyEigenFrame.lean#L19-L21

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_7b.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RiemannLatticeEigenProjectionStatement
import Definitions.hex_88.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsotropicEigencomponentConjugateFormStatement
import Definitions.hex_1b.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_QuotientFamilyEigenFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.SchurGram
open NumberField Matrix Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree
  GroundTheory.Heights₂.Heights.Regular
variable {V O : Type} [AddCommGroup V] [Module ℂ V] [CommRing O]

theorem GlobalTheory.CompanionTheory.Ar.Cusp.SchurGram.mem_eigSp_iff (B : O →+* Module.End ℂ V) (s : O →+* ℂ) (y : V) :
    y ∈ eigSp B s ↔ ∀ a, B a y = s a • y := by sorry
