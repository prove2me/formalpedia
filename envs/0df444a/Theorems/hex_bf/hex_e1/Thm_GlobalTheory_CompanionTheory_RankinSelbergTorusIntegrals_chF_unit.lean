-- Prove2me | Theorems.hex_bf.hex_e1.Thm_GlobalTheory_CompanionTheory_RankinSelbergTorusIntegrals_chF_unit
-- name    : GlobalTheory.CompanionTheory.RankinSelbergTorusIntegrals.chF_unit
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:16:46.867747+00:00
-- url     : https://prove2.me/theorems/bfe11cfb-acfa-5d6f-b0e2-6881e99e99e3
-- title:
--   Rankin Selberg Torus Integrals: ch F unit
-- statement:
--   The Rankin Selberg Torus Integrals construction uses the ch F unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergThirdOfSecondFourth.lean#L384-L385
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergThirdOfSecondFourth.lean#L384-L385

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_af.hex_07.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergThirdOfSecondFourth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open GroundTheory.LocalField GroundTheory.Automorphic
open Ad3 Ad3.R
open scoped ValuativeRel ENNReal ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinSelbergTorusIntegrals
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.RankinSelbergTorusIntegrals.chF_unit (c : Fˣ →* ℂˣ) (w : ℂ) (a : Fˣ) : chF c w (a : F) = ((c a : ℂˣ) : ℂ) * mp a w := by sorry
