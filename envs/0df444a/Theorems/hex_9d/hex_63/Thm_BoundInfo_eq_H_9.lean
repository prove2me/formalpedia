-- Prove2me | Theorems.hex_9d.hex_63.Thm_BoundInfo_eq_H_9
-- name    : BoundInfo.eq_H_9
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-09T04:21:07.14306+00:00
-- url     : https://prove2.me/theorems/9d6313a9-a151-5477-ade5-c37de0b64bfc
-- title:
--   Eq. (H.9): the Renner–Wolf candidate has $S(X;Y\|Z)>0$ for $0\le a<\sqrt2/8$
-- statement:
--   $\frac1{4\sqrt2}=\frac{\sqrt2}8$, and for every $0\le a<\frac{\sqrt2}8$ the Renner–Wolf candidate has $S(X;Y\|Z)>0$.
--
--   Differences from the source:
--   - encoding: S(X;Y‖Z): supremum of the achievable rates over all finite-round interactive authenticated public-discussion protocols with private randomness (Appendix A, p. 8) → secretKeyRate: ⨆ in EReal over sequences of KeyProtocol (Alice speaks in even rounds, Bob in odd ones, unused rounds allowed; messages in Fin M; private randomness in Fin a, Fin b with real-valued laws; keys in Fin K with K ≥ 1), with P(K_A ≠ K_B) → 0, log₂K − H(K_A) → 0, I(K_A; Zⁿ, F) → 0 and rate liminf (1/n) log₂ K; reason: every finite-round protocol with finite message alphabets has this form, and a randomized strategy is a mixture of finitely many deterministic ones; the EReal supremum and liminf are the true ones
--   - encoding: Eve's alphabet: two shared symbols and the eight cross-block cells (H.1)-(H.3) → Fin 2 ⊕ {p : Fin 4 × Fin 4 // IsCrossCell p}; reason: relabelling of the alphabet
-- source:
--   Pauwels, Gisin, Renner, arXiv:2607.25838v2, Eq. (H.9) (Renner–Wolf candidate is key-distillable for a < √2/8), p. 15

import Mathlib
import Definitions.hex_94.hex_d0.Def_BoundInfo_InfoTheory
import Definitions.hex_bb.hex_53.Def_BoundInfo_PauwelsSecretKeyRate
import Definitions.hex_c8.hex_57.Def_BoundInfo_RennerWolf

set_option autoImplicit false

open Classical

namespace BoundInfo

/-- Eq. (H.9), arXiv:2607.25838v2, p. 15: the Renner–Wolf candidate has
`S(X;Y‖Z) > 0` for `0 ≤ a < 1/(4√2) = √2/8`. -/
theorem eq_H_9 :
    1 / (4 * Real.sqrt 2) = Real.sqrt 2 / 8 ∧
    ∀ a : ℝ, 0 ≤ a → a < Real.sqrt 2 / 8 → 0 < secretKeyRate (rwSource a) := by sorry

end BoundInfo
