-- Prove2me | Theorems.hex_55.hex_9d.Thm_ExpAssortNest_theorem_11
-- name    : ExpAssortNest.theorem_11
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T22:18:50.314387+00:00
-- url     : https://prove2.me/theorems/559d328e-7e30-54e3-ae76-84eb7766981d
-- title:
--   Theorem 11 — every identifying (adaptive) design needs at least ⌈log₂ n⌉ experiments
-- statement:
--   Let a (possibly adaptive) design of $T$ experiments, with the control $[n]$ observed in addition, enable nest identification for $n$ items under the Nested Logit model with Assumption 1: some decoder recovers the nest partition from the exact observations, for every such model. Then $T\ge\lceil\log_2 n\rceil$; in particular $|S|=\Omega(\log n)$.
--
--   Differences from the source:
--   - generalization: |S| = Ω(log n) → T ≥ ⌈log₂ n⌉ (Nat.clog 2 n); reason: explicit bound shown in the proof (Step 2, p. 33); it implies Ω(log n)
--   - generalization: the design's observations φ(·, S_t), t = 1..T → the decoder (and the policy) also see the control φ(·, [n]) for free; reason: more information only makes identification easier, so the lower bound covers more designs
--   - reading: a design that 'enables nest identification' (Definition 2) → ∃ decoder from the transcript to the set of nests, correct for every Nested Logit model with outside option satisfying Assumption 1; adaptive choices are functions of the transcript; reason: Definition 2 and the proof's setting (p. 32)
--   - encoding: items [n] = {1,…,n}, outside option 0, digit positions ℓ = 1..L, digits 0..b−1, adjacency entries in {0, 1, null} → Fin n, none : Option (Fin n), Fin L, Fin b, Option Bool (none = null); reason: Lean convention; same instances
-- source:
--   Yu, Ma and Zhao, Experimental Assortments for Choice Estimation and Nest Identification, arXiv:2602.16137v2, Theorem 11, pp. 32–33

import Mathlib
import Definitions.hex_6d.hex_d7.Def_ExpAssortNest_NestedLogit
import Definitions.hex_37.hex_2f.Def_ExpAssortNest_Identifiability
import Definitions.hex_0f.hex_5b.Def_ExpAssortNest_AdaptiveDesign

namespace ExpAssortNest

/-- **Theorem 11** (Yu, Ma and Zhao, Experimental Assortments for Choice Estimation and Nest
Identification, arXiv:2602.16137v2, Theorem 11, p. 32). For any experiment design `S`, adaptive
or non-adaptive, that enables nest identification for `n` items under the Nested Logit model
satisfying Assumption 1, `|S| = Ω(log n)`.

**Formalization Note.** A design of `T` experiments is an adaptive policy run for `T` rounds
(a non-adaptive design is a policy ignoring the transcript); the control `[n]` is observed in
addition, for free. The conclusion is the explicit bound `T ≥ ⌈log₂ n⌉` (`Nat.clog 2 n`)
established in the proof (Step 2, p. 33), which implies `|S| = Ω(log n)`. -/
theorem theorem_11 (n : ℕ) (pol : AdaptivePolicy n) (T : ℕ)
    (hid : EnablesIdentification pol T) : Nat.clog 2 n ≤ T := by sorry

end ExpAssortNest
