-- Prove2me | Theorems.hex_bd.hex_36.Thm_BoundInfo_theorem_2
-- name    : BoundInfo.theorem_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-09T04:21:54.339211+00:00
-- url     : https://prove2.me/theorems/bd36ea3e-bdc8-53e8-8ea7-329b4a5ce599
-- title:
--   Theorem 2: the Table II family has $S>0$ for $3<\alpha\le5$ and $I_{\rm form}=0$ for $2\le\alpha\le3$
-- statement:
--   The family of Table II ($2\le\alpha\le5$, $\beta=5-\alpha$, $P_{XY}(x,y)=w(y-x)/21$, Eve sees $\perp$ on the diagonal and the ordered pair off it) satisfies $S(X;Y\|Z)>0$ for every $3<\alpha\le5$, whereas $I_{\rm form}(X;Y\mid Z)=0$ for every $2\le\alpha\le3$. Both halves are stated.
--
--   Differences from the source:
--   - encoding: S(X;Y‖Z): supremum of the achievable rates over all finite-round interactive authenticated public-discussion protocols with private randomness (Appendix A, p. 8) → secretKeyRate: ⨆ in EReal over sequences of KeyProtocol (Alice speaks in even rounds, Bob in odd ones, unused rounds allowed; messages in Fin M; private randomness in Fin a, Fin b with real-valued laws; keys in Fin K with K ≥ 1), with P(K_A ≠ K_B) → 0, log₂K − H(K_A) → 0, I(K_A; Zⁿ, F) → 0 and rate liminf (1/n) log₂ K; reason: every finite-round protocol with finite message alphabets has this form, and a randomized strategy is a mixture of finitely many deterministic ones; the EReal supremum and liminf are the true ones
--   - reading: I_form(X;Y|Z), described in words on p. 1 (minimal rate of pre-shared secret bits to generate (X, Y) by public discussion with a transcript simulable from Z), precise definition in Renner–Wolf [19] → formationCost: ⨅ in EReal of the rates R ≥ 0 such that for every ε > 0 and all N ≥ N₀ a protocol with ⌊RN⌋ shared uniform secret bits, private randomness and interactive public communication C outputs X'ᴺ, Y'ᴺ with (X'ᴺ, Y'ᴺ, C) within statistical distance ε of (Xᴺ, Yᴺ, W(Zᴺ)) for some channel W; reason: the paper gives only the verbal description and cites [19]; the brief declares this reading
--   - encoding: X, Y ∈ F₃, Eve's symbol ⊥ on the diagonal and (x, y) off it → ZMod 3 and Option (ZMod 3 × ZMod 3) with none = ⊥ (the diagonal symbols some (x, x) have probability zero); reason: relabelling; zero-probability symbols change no quantity
-- source:
--   Pauwels, Gisin, Renner, arXiv:2607.25838v2, Theorem 2, p. 4

import Mathlib
import Definitions.hex_94.hex_d0.Def_BoundInfo_InfoTheory
import Definitions.hex_bb.hex_53.Def_BoundInfo_PauwelsSecretKeyRate
import Definitions.hex_f5.hex_a1.Def_BoundInfo_PauwelsFormationCost
import Definitions.hex_8b.hex_bf.Def_BoundInfo_Horodecki

set_option autoImplicit false

open Classical

namespace BoundInfo

/-- Theorem 2, arXiv:2607.25838v2, p. 4: the family of Table II satisfies `S(X;Y‖Z) > 0` for
every `3 < α ≤ 5`, whereas `I_form(X;Y|Z) = 0` for `2 ≤ α ≤ 3`. -/
theorem theorem_2 :
    (∀ α : ℝ, 3 < α → α ≤ 5 → 0 < secretKeyRate (horSource α)) ∧
    (∀ α : ℝ, 2 ≤ α → α ≤ 3 → formationCost (horSource α) = 0) := by sorry

end BoundInfo
