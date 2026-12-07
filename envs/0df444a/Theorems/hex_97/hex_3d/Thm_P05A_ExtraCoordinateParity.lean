-- Prove2me | Theorems.hex_97.hex_3d.Thm_P05A_ExtraCoordinateParity
-- name    : P05A_ExtraCoordinateParity
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-06T17:08:32.211048+00:00
-- url     : https://prove2.me/theorems/973d260e-458c-5204-84e5-bcebce0ce7a1
-- title:
--   Every extra coordinate is parity at the minimum support bound
-- statement:
--   For a Boolean probability distribution whose every k-coordinate marginal is uniform, assume its support has exactly 2^k points. Choose k distinct baseline coordinates and any additional coordinate. Then on the support the extra coordinate is a function of the baseline, and this function is their parity plus a fixed bit. This is the extra-coordinate equality-case subtheorem; it does not assert the complete classification of all such distributions or the parity-block total-variation counterexample.
-- source:
--   Scoped equality-case result from the P05-A finite uniform-marginals analysis.

import Definitions.hex_6a.hex_9b.Def_P05A_ParityOnUniformSupport

theorem P05A_ExtraCoordinateParity {N k : ℕ} (hk : 2 ≤ k) (hN : k ≤ N) (p : P05UniformSupport.BitString N → ℝ) (hp : P05UniformSupport.IsPMF p) (hu : P05UniformSupport.KUniform (N := N) (k := k) p) (heq : (P05UniformSupport.supportPoints p).card = Fintype.card (P05UniformSupport.BitString k)) (e : Fin k → Fin N) (he : Function.Injective e) (j : Fin N) (hj : ∀ r, e r ≠ j) : ∃ f : P05UniformSupport.BitString k → Bool, (∀ x : {x // p x ≠ 0}, f (fun r => x.1 (e r)) = x.1 j) ∧ (∀ y, P05UniformSupport.bitValue (f y) = P05UniformSupport.parity y + P05UniformSupport.bitValue (f (P05UniformSupport.allFalse k))) := by sorry
