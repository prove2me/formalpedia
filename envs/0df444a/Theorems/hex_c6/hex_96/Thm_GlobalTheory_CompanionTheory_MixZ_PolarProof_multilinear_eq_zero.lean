-- Prove2me | Theorems.hex_c6.hex_96.Thm_GlobalTheory_CompanionTheory_MixZ_PolarProof_multilinear_eq_zero
-- name    : GlobalTheory.CompanionTheory.MixZ.PolarProof.multilinear_eq_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:17:14.244077+00:00
-- url     : https://prove2.me/theorems/c696f4be-a7d8-503f-8f07-57a85f201814
-- title:
--   Polar Proof: multilinear eq zero
-- statement:
--   The Polar Proof construction uses the multilinear eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MixedPolarizationIdentity.lean#L12-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MixedPolarizationIdentity.lean#L12-L71

import Mathlib
import Definitions.hex_fa.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSmoothHermCombLine
import Definitions.hex_a0.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MixedPolarizationIdentity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.ArInt
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MixZ GlobalTheory.CompanionTheory.MixZ.PolarProof

theorem GlobalTheory.CompanionTheory.MixZ.PolarProof.multilinear_eq_zero {V : Type} [AddCommGroup V] {N : ℕ}
    (M : MultilinearMap ℤ (fun _ : Fin N => V) ℝ)
    (hs : ∀ (a : Fin N → V) (σ : Equiv.Perm (Fin N)), M (a ∘ σ) = M a)
    (hd : ∀ x : V, M (fun _ => x) = 0) (a : Fin N → V) : M a = 0 := by sorry
