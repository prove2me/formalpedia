-- Prove2me | Theorems.hex_72.hex_3c.Thm_GlobalTheory_CompanionTheory_GapPolyProof_pow_dvd_dd
-- name    : GlobalTheory.CompanionTheory.GapPolyProof.pow_dvd_dd
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-24T11:43:34.94807+00:00
-- url     : https://prove2.me/theorems/723c6930-cc98-4416-8235-216383b5eabf
-- title:
--   Gap Poly Proof: pow dvd dd
-- statement:
--   The Gap Poly Proof construction uses the pow dvd dd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CountLeOfDvd.lean#L104-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CountLeOfDvd.lean#L104-L119

import Mathlib
import Definitions.hex_71.hex_b2.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_GapAbsOf
import Definitions.hex_c5.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CountLeOfDvd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GapPolyProof
variable {E : Type*} [AddCommGroup E] [Module ℂ E]

theorem GlobalTheory.CompanionTheory.GapPolyProof.pow_dvd_dd [FiniteDimensional ℂ E] (S : Multiset ℂ) (n : ℕ) (hS : Multiset.card S = n + 1)
    (T : Module.End ℂ E) (v : ℕ → E) (x : E)
    (h0 : v 0 = x) (hn : v (n + 1) = 0)
    (hrec : ∀ j ≤ n, v (j + 1) - T (v j) = (((-1 : ℂ) ^ (j + 1)) * S.esymm (j + 1)) • x)
    (ψ : E →ₗ[ℂ] ℂ) (z : ℂ) (hz : ¬ T.HasEigenvalue z) :
    (X - C z) ^ (S.count z) ∣ dd n v ψ := by sorry
