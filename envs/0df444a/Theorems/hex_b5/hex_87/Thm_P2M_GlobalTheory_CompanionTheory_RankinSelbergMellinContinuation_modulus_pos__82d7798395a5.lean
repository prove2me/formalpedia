-- Prove2me | Theorems.hex_b5.hex_87.Thm_P2M_GlobalTheory_CompanionTheory_RankinSelbergMellinContinuation_modulus_pos__82d7798395a5
-- name    : P2M_GlobalTheory_CompanionTheory_RankinSelbergMellinContinuation_modulus_pos__82d7798395a5
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:09:41.176818+00:00
-- url     : https://prove2.me/theorems/b5876898-4592-5dd2-86d4-a1ff22ec3404
-- title:
--   P2 M Global Theory Companion Theory Rankin Selberg Mellin Continuation modulus pos  82d7798395a5: P2 M Global Theory Companion Theory Rankin Selberg Mellin Continuation modulus pos  82d7798395a5
-- statement:
--   The P2 M Global Theory Companion Theory Rankin Selberg Mellin Continuation modulus pos  82d7798395a5 construction uses the P2 M Global Theory Companion Theory Rankin Selberg Mellin Continuation modulus pos  82d7798395a5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergMeromorphicContinuation.lean#L74-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergMeromorphicContinuation.lean#L74-L75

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

theorem P2M_GlobalTheory_CompanionTheory_RankinSelbergMellinContinuation_modulus_pos__82d7798395a5 (a : Fˣ) : (0 : ℝ) < modulus (a : F) := by sorry

alias «GlobalTheory».«CompanionTheory».«RankinSelbergMellinContinuation».«modulus_pos'» := P2M_GlobalTheory_CompanionTheory_RankinSelbergMellinContinuation_modulus_pos__82d7798395a5
