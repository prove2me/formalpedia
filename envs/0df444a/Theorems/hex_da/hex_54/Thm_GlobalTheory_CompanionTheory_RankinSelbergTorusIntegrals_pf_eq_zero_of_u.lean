-- Prove2me | Theorems.hex_da.hex_54.Thm_GlobalTheory_CompanionTheory_RankinSelbergTorusIntegrals_pf_eq_zero_of_u
-- name    : GlobalTheory.CompanionTheory.RankinSelbergTorusIntegrals.pf_eq_zero_of_u
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:16:46.55857+00:00
-- url     : https://prove2.me/theorems/da54c582-608a-546d-8d11-87ef04128e4b
-- title:
--   Rankin Selberg Torus Integrals: pf eq zero of u
-- statement:
--   The Rankin Selberg Torus Integrals construction uses the pf eq zero of u property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergThirdOfSecondFourth.lean#L123-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergThirdOfSecondFourth.lean#L123-L129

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

theorem GlobalTheory.CompanionTheory.RankinSelbergTorusIntegrals.pf_eq_zero_of_u {ψ : AddChar F Circle} {φ : (Fin 2 → F) → ℂ} {M : ℤ}
    (hM : ∀ r, φ r ≠ 0 → r 0 ∈ valBall F M ∧ r 1 ∈ valBall F M) {u : F} (hu : u ∉ valBall F M) (t : F) :
    pf ψ φ u t = 0 := by sorry
