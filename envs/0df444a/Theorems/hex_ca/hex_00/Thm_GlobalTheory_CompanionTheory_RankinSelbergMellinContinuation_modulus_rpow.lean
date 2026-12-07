-- Prove2me | Theorems.hex_ca.hex_00.Thm_GlobalTheory_CompanionTheory_RankinSelbergMellinContinuation_modulus_rpow
-- name    : GlobalTheory.CompanionTheory.RankinSelbergMellinContinuation.modulus_rpow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:10:07.487042+00:00
-- url     : https://prove2.me/theorems/ca00f5f4-2252-5e35-bf8d-560eab30c508
-- title:
--   Rankin Selberg Mellin Continuation: modulus rpow
-- statement:
--   The Rankin Selberg Mellin Continuation construction uses the modulus rpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergMeromorphicContinuation.lean#L77-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergMeromorphicContinuation.lean#L77-L84

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_c1.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergMeromorphicContinuation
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
open GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.GodementSectionLocal
open GroundTheory.Automorphic.GLnLocal (integralGL)
open scoped ValuativeRel ENNReal ComplexConjugate
open Ad3
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinSelbergMellinContinuation
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem GlobalTheory.CompanionTheory.RankinSelbergMellinContinuation.modulus_rpow (a : Fˣ) (t : ℝ) :
    (modulus (a : F) : ℝ) ^ t = ((residueCard F : ℝ) ^ (-t)) ^ ord (a : F) := by sorry
