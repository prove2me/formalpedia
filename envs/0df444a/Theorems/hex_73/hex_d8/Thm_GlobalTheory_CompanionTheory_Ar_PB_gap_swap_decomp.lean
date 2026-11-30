-- Prove2me | Theorems.hex_73.hex_d8.Thm_GlobalTheory_CompanionTheory_Ar_PB_gap_swap_decomp
-- name    : GlobalTheory.CompanionTheory.Ar.PB.gap_swap_decomp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T00:50:55.440802+00:00
-- url     : https://prove2.me/theorems/73d869a4-26a1-406a-ae5a-f40711c66833
-- title:
--   PB: gap swap decomp
-- statement:
--   The PB construction uses the gap swap decomp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/EtaleAwayOfIsEtaleAtOffSubmonoid.lean#L44-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/EtaleAwayOfIsEtaleAtOffSubmonoid.lean#L44-L51

import Mathlib
import Definitions.hex_67.hex_1a.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_PairRelationOfScaledRatio
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_d4.hex_52.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_EtaleAwayOfIsEtaleAtOffSubmonoid
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB

theorem GlobalTheory.CompanionTheory.Ar.PB.gap_swap_decomp : ∀ (Ψ : Type) [DecidableEq Ψ] (N : ℕ) (τ : Ψ) (a b : Fin N), (b : ℕ) = a + 1 → ∀ lam : Ψ × Fin N → ℝ, let u := gap lam (τ, a); let c := fun p => gap lam p + u / 2 * (xiCoef τ a p : ℝ); c (τ, a) = 0 ∧ (∀ p, gap lam p = c p - u / 2 * (xiCoef τ a p : ℝ)) ∧ ∀ p, gap (lam ∘ Equiv.swap (τ, a) (τ, b)) p = c p + u / 2 * (xiCoef τ a p : ℝ) := by sorry
