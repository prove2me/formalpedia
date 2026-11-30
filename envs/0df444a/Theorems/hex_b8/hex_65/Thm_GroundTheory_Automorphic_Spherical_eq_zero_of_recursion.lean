-- Prove2me | Theorems.hex_b8.hex_65.Thm_GroundTheory_Automorphic_Spherical_eq_zero_of_recursion
-- name    : GroundTheory.Automorphic.Spherical.eq_zero_of_recursion
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T15:27:29.213783+00:00
-- url     : https://prove2.me/theorems/b8655193-6025-5889-bc4a-e1ef72c4b57d
-- title:
--   Spherical: eq zero of recursion
-- statement:
--   The Spherical construction uses the eq zero of recursion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldRecursion.lean#L229-L360
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldRecursion.lean#L229-L360

import Mathlib
import Definitions.hex_ea.hex_ec.Def_GroundTheory_AutomorphicForms_SatakeTriangular
import Definitions.hex_56.hex_72.Def_GroundTheory_AutomorphicForms_MacdonaldRecursion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Spherical
open Finset
variable {n : ℕ}

theorem GroundTheory.Automorphic.Spherical.eq_zero_of_recursion (κ : Finset (Fin n) → ℝ) (hκ : ∀ S, 0 < κ S) (E : ℕ → ℂ)
    (hE : E n ≠ 0) (f : (Fin n → ℤ) → ℂ)
    (hrec : ∀ l : Fin n → ℤ, Antitone l → ∀ r ≤ n,
      E r * f l = ∑ S ∈ Finset.univ.powersetCard r, (κ S : ℂ) * f (l + lamS S))
    (hsort : ∀ l : Fin n → ℤ, Antitone l → ∀ S : Finset (Fin n),
      f (l + lamS S) = 0 ∨ ∃ σ : Equiv.Perm (Fin n), Antitone ((l + lamS S) ∘ σ) ∧
        f (l + lamS S) = f ((l + lamS S) ∘ σ))
    (h0 : f 0 = 0) : ∀ l : Fin n → ℤ, Antitone l → f l = 0 := by sorry
