-- Prove2me | Theorems.hex_bc.hex_13.Thm_BoundInfo_theorem_1
-- name    : BoundInfo.theorem_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-09T04:21:53.603585+00:00
-- url     : https://prove2.me/theorems/bc1380cc-415f-562e-9dfc-f1b9ee7a05a5
-- title:
--   Theorem 1: the Table I source has bipartite bound information, $S(X;Y\|Z)=0<I(X;Y{\downarrow}Z)\le I_{\rm form}(X;Y\mid Z)$
-- statement:
--   The source of Table I ($X,Y\in\{0,1\}$, $Z\in\{0,1,\perp\}$, slices $M_0=\frac1{36}\begin{pmatrix}5&2\\2&0\end{pmatrix}$, $M_1=\frac1{36}\begin{pmatrix}0&2\\2&5\end{pmatrix}$, $M_\perp=\frac1{36}\begin{pmatrix}5&4\\4&5\end{pmatrix}$) has bipartite bound information: $S(X;Y\|Z)=0<I(X;Y{\downarrow}Z)\le I_{\rm form}(X;Y\mid Z)$ (4). All three clauses are stated; the last is the inequality of Renner and Wolf [19] quoted as Eq. (3).
--
--   Differences from the source:
--   - encoding: S(X;Y‖Z): supremum of the achievable rates over all finite-round interactive authenticated public-discussion protocols with private randomness (Appendix A, p. 8) → secretKeyRate: ⨆ in EReal over sequences of KeyProtocol (Alice speaks in even rounds, Bob in odd ones, unused rounds allowed; messages in Fin M; private randomness in Fin a, Fin b with real-valued laws; keys in Fin K with K ≥ 1), with P(K_A ≠ K_B) → 0, log₂K − H(K_A) → 0, I(K_A; Zⁿ, F) → 0 and rate liminf (1/n) log₂ K; reason: every finite-round protocol with finite message alphabets has this form, and a randomized strategy is a mixture of finitely many deterministic ones; the EReal supremum and liminf are the true ones
--   - encoding: I(X;Y↓Z) = inf over channels Z → Z̄ of I(X;Y|Z̄) (Eq. (2), p. 2) → intrinsicInfo: ⨅ in EReal over channels κ : Z → Fin k → ℝ, every k ∈ ℕ; reason: every finite output alphabet is some Fin k up to relabelling; the EReal infimum is the true infimum
--   - reading: I_form(X;Y|Z), described in words on p. 1 (minimal rate of pre-shared secret bits to generate (X, Y) by public discussion with a transcript simulable from Z), precise definition in Renner–Wolf [19] → formationCost: ⨅ in EReal of the rates R ≥ 0 such that for every ε > 0 and all N ≥ N₀ a protocol with ⌊RN⌋ shared uniform secret bits, private randomness and interactive public communication C outputs X'ᴺ, Y'ᴺ with (X'ᴺ, Y'ᴺ, C) within statistical distance ε of (Xᴺ, Yᴺ, W(Zᴺ)) for some channel W; reason: the paper gives only the verbal description and cites [19]; the brief declares this reading
--   - encoding: X, Y ∈ {0,1}, Z ∈ {0,1,⊥} → Fin 2, Fin 2, Option (Fin 2) with none = ⊥; reason: relabelling of the alphabets
-- source:
--   Pauwels, Gisin, Renner, arXiv:2607.25838v2, Theorem 1, p. 3

import Mathlib
import Definitions.hex_94.hex_d0.Def_BoundInfo_InfoTheory
import Definitions.hex_bb.hex_53.Def_BoundInfo_PauwelsSecretKeyRate
import Definitions.hex_f5.hex_a1.Def_BoundInfo_PauwelsFormationCost
import Definitions.hex_d2.hex_22.Def_BoundInfo_PauwelsTableI

set_option autoImplicit false

open Classical

namespace BoundInfo

/-- Theorem 1, arXiv:2607.25838v2, p. 3: the source of Table I has bipartite bound information,
`S(X;Y‖Z) = 0 < I(X;Y↓Z) ≤ I_form(X;Y|Z)` (4). -/
theorem theorem_1 :
    secretKeyRate tableI = 0 ∧ 0 < intrinsicInfo tableI ∧
      intrinsicInfo tableI ≤ formationCost tableI := by sorry

end BoundInfo
