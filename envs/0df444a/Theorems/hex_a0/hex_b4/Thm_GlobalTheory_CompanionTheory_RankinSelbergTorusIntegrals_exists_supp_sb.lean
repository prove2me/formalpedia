-- Prove2me | Theorems.hex_a0.hex_b4.Thm_GlobalTheory_CompanionTheory_RankinSelbergTorusIntegrals_exists_supp_sb
-- name    : GlobalTheory.CompanionTheory.RankinSelbergTorusIntegrals.exists_supp_sb
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:12:45.082153+00:00
-- url     : https://prove2.me/theorems/a0b4ec6c-9281-56e4-bff7-2f9d8f9d3761
-- title:
--   Rankin Selberg Torus Integrals: exists supp sb
-- statement:
--   The Rankin Selberg Torus Integrals construction uses the exists supp sb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergThirdOfSecondFourth.lean#L107-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergThirdOfSecondFourth.lean#L107-L121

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

theorem GlobalTheory.CompanionTheory.RankinSelbergTorusIntegrals.exists_supp_sb {φ : (Fin 2 → F) → ℂ} (hφ : SB φ) :
    ∃ M : ℤ, ∀ r, φ r ≠ 0 → r 0 ∈ valBall F M ∧ r 1 ∈ valBall F M := by sorry
