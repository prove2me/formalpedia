-- Prove2me | Theorems.hex_ae.hex_01.Thm_BoundInfo_corollary_3
-- name    : BoundInfo.corollary_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-09T04:21:54.882911+00:00
-- url     : https://prove2.me/theorems/ae0151c4-98fe-5c14-9eef-98bec93cbc02
-- title:
--   Corollary 3: $K_D^{\leftrightarrow}(\sigma_\alpha)\ge S(X;Y\|Z)>0$ for $3<\alpha\le5$
-- statement:
--   For every $3<\alpha\le5$, the key distillable from $\sigma_\alpha$ by local operations and two-way public communication (Eve holding a purification) satisfies $K_D^{\leftrightarrow}(\sigma_\alpha)\ge S(X;Y\|Z)>0$, where $S$ is the secret-key rate of the standard-basis source of Table II. In particular every bound-entangled member, $3<\alpha\le4$, has $K_D^{\leftrightarrow}(\sigma_\alpha)>0$.
--
--   Differences from the source:
--   - reading: K_D^↔(σ_α), the two-way distillable key of Horodecki et al. [36, 37], described in words at (I.47) → twoWayDistillableKey: infimum over purifications ψ of σ_α of the supremal rate liminf (1/n) log₂ K_n of LOPC protocols (alternating local instruments given by Kraus operators, broadcast outcomes, key POVMs) whose trace-norm distance to the ideal key state (1/K) ∑ₖ |kk⟩⟨kk| ⊗ ρ_{EⁿC} tends to 0; reason: the paper defines K_D^↔ only in words and cites [36, 37]; the brief declares this reading
--   - encoding: S(X;Y‖Z): supremum of the achievable rates over all finite-round interactive authenticated public-discussion protocols with private randomness (Appendix A, p. 8) → secretKeyRate: ⨆ in EReal over sequences of KeyProtocol (Alice speaks in even rounds, Bob in odd ones, unused rounds allowed; messages in Fin M; private randomness in Fin a, Fin b with real-valued laws; keys in Fin K with K ≥ 1), with P(K_A ≠ K_B) → 0, log₂K − H(K_A) → 0, I(K_A; Zⁿ, F) → 0 and rate liminf (1/n) log₂ K; reason: every finite-round protocol with finite message alphabets has this form, and a randomized strategy is a mixture of finitely many deterministic ones; the EReal supremum and liminf are the true ones
--   - encoding: X, Y ∈ F₃, Eve's symbol ⊥ on the diagonal and (x, y) off it → ZMod 3 and Option (ZMod 3 × ZMod 3) with none = ⊥ (the diagonal symbols some (x, x) have probability zero); reason: relabelling; zero-probability symbols change no quantity
-- source:
--   Pauwels, Gisin, Renner, arXiv:2607.25838v2, Corollary 3, p. 4

import Mathlib
import Definitions.hex_94.hex_d0.Def_BoundInfo_InfoTheory
import Definitions.hex_bb.hex_53.Def_BoundInfo_PauwelsSecretKeyRate
import Definitions.hex_8b.hex_bf.Def_BoundInfo_Horodecki
import Definitions.hex_b9.hex_36.Def_BoundInfo_QuantumStates
import Definitions.hex_bf.hex_58.Def_BoundInfo_PauwelsDistillableKey

set_option autoImplicit false

open Classical

namespace BoundInfo

/-- Corollary 3, arXiv:2607.25838v2, p. 4 (proof in Sec. I.7, (I.47)): for every `3 < α ≤ 5`, the
key distillable from `σ_α` by local operations and two-way public communication satisfies
`K_D^↔(σ_α) ≥ S(X;Y‖Z) > 0`, with `S` the secret-key rate of the standard-basis source of
Table II. In particular, all bound-entangled members, `3 < α ≤ 4`, have positive two-way
distillable key. -/
theorem corollary_3 :
    (∀ α : ℝ, 3 < α → α ≤ 5 →
      secretKeyRate (horSource α) ≤ twoWayDistillableKey (horodeckiState α) ∧
        0 < secretKeyRate (horSource α)) ∧
    (∀ α : ℝ, 3 < α → α ≤ 4 → 0 < twoWayDistillableKey (horodeckiState α)) := by sorry

end BoundInfo
