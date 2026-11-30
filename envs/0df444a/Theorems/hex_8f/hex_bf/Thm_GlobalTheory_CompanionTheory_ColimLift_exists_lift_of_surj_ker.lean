-- Prove2me | Theorems.hex_8f.hex_bf.Thm_GlobalTheory_CompanionTheory_ColimLift_exists_lift_of_surj_ker
-- name    : GlobalTheory.CompanionTheory.ColimLift.exists_lift_of_surj_ker
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T00:51:33.958463+00:00
-- url     : https://prove2.me/theorems/8fbf4477-5697-4a2d-9088-edb11a68041b
-- title:
--   Colim Lift: exists lift of surj ker
-- statement:
--   The Colim Lift construction uses the exists lift of surj ker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsLiftOfSurjKer.lean#L46-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsLiftOfSurjKer.lean#L46-L74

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

theorem GlobalTheory.CompanionTheory.ColimLift.exists_lift_of_surj_ker
    (hι : ∀ n x, ι (n + 1) (f n x) = ι n x)
    (t0 : ∀ n x, t n 0 x = x) (tS : ∀ n k x, t n (k + 1) x = f (n + k) (t n k x))
    (surj : ∀ (m : ℕ) (v : Fin m → L), ∃ n, ∃ w : Fin m → G n, ∀ i, ι n (w i) = v i)
    (ker : ∀ n x, ι n x = 0 → ∃ k, t n k x = 0)
    {T : Type} [CommRing T] (y : ∀ n, G n →+* T) (hy : ∀ n x, y (n + 1) (f n x) = y n x) :
    ∃ z : L →+* T, ∀ n x, z (ι n x) = y n x := by sorry
