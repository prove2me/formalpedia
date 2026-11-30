-- Prove2me | Theorems.hex_b9.hex_fe.Thm_GlobalTheory_CompanionTheory_ColimLift_eq_of_same_stage
-- name    : GlobalTheory.CompanionTheory.ColimLift.eq_of_same_stage
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:16:22.020362+00:00
-- url     : https://prove2.me/theorems/b9fe9501-795e-4e52-b910-d0bb02423a8d
-- title:
--   Colim Lift: eq of same stage
-- statement:
--   The Colim Lift construction uses the eq of same stage property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsLiftOfSurjKer.lean#L20-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsLiftOfSurjKer.lean#L20-L28

import Mathlib
import Definitions.hex_b2.hex_60.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsLiftOfSurjKer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ColimLift
variable {G : ℕ → Type} [∀ n, CommRing (G n)] (f : ∀ n, G n →+* G (n + 1))
  {L : Type} [CommRing L] (ι : ∀ n, G n →+* L)
  (t : ∀ n k, G n → G (n + k))

theorem GlobalTheory.CompanionTheory.ColimLift.eq_of_same_stage {T : Type} [CommRing T] (y : ∀ n, G n →+* T)
    (t0 : ∀ n x, t n 0 x = x) (tS : ∀ n k x, t n (k + 1) x = f (n + k) (t n k x))
    (ker : ∀ n x, ι n x = 0 → ∃ k, t n k x = 0)
    (hy : ∀ n x, y (n + 1) (f n x) = y n x) (n : ℕ) (a b : G n) (h : ι n a = ι n b) :
    y n a = y n b := by sorry
