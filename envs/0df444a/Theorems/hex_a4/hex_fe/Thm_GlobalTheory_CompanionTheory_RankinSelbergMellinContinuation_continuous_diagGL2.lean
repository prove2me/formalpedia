-- Prove2me | Theorems.hex_a4.hex_fe.Thm_GlobalTheory_CompanionTheory_RankinSelbergMellinContinuation_continuous_diagGL2
-- name    : GlobalTheory.CompanionTheory.RankinSelbergMellinContinuation.continuous_diagGL2
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:16:28.41528+00:00
-- url     : https://prove2.me/theorems/a4fe0fc7-6da4-54bf-996f-b71689e8fc1d
-- title:
--   Rankin Selberg Mellin Continuation: continuous diag GL2
-- statement:
--   The Rankin Selberg Mellin Continuation construction uses the continuous diag GL2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergMeromorphicContinuation.lean#L242-L260
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergMeromorphicContinuation.lean#L242-L260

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

theorem GlobalTheory.CompanionTheory.RankinSelbergMellinContinuation.continuous_diagGL2 (κ : GL (Fin 2) F) :
    Continuous fun a : Fˣ => (dg2 a 1 * κ : GL (Fin 2) F) := by sorry
