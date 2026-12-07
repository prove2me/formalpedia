-- Prove2me | Theorems.hex_be.hex_51.Thm_GlobalTheory_CompanionTheory_MixZ_PolarProof_eq_of_diag
-- name    : GlobalTheory.CompanionTheory.MixZ.PolarProof.eq_of_diag
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T15:21:04.201098+00:00
-- url     : https://prove2.me/theorems/be51fce0-20aa-5b28-bf85-617ed60818f1
-- title:
--   Polar Proof: eq of diag
-- statement:
--   The Polar Proof construction uses the eq of diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MixedPolarizationIdentity.lean#L73-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MixedPolarizationIdentity.lean#L73-L105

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

theorem GlobalTheory.CompanionTheory.MixZ.PolarProof.eq_of_diag {V : Type} [AddCommGroup V] {N : ℕ} (S T : (Fin N → V) → ℝ)
    (hS : ∀ (a : Fin N → V) (σ : Equiv.Perm (Fin N)), S (a ∘ σ) = S a)
    (hT : ∀ (a : Fin N → V) (σ : Equiv.Perm (Fin N)), T (a ∘ σ) = T a)
    (aS : ∀ (a : Fin N → V) (j : Fin N) (b c : V), S (Function.update a j (b + c)) =
      S (Function.update a j b) + S (Function.update a j c))
    (aT : ∀ (a : Fin N → V) (j : Fin N) (b c : V), T (Function.update a j (b + c)) =
      T (Function.update a j b) + T (Function.update a j c))
    (hd : ∀ x : V, S (fun _ => x) = T (fun _ => x)) (a : Fin N → V) : S a = T a := by sorry
