-- Prove2me | Theorems.hex_9d.hex_16.Thm_KeylQIT_Channels_corollary_2_3_3
-- name    : KeylQIT.Channels.corollary_2_3_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T13:18:47.409223+00:00
-- url     : https://prove2.me/theorems/9d163506-ef92-5053-9ff1-44208d465ccc
-- title:
--   Corollary 2.3.3 (Kraus form) — $T(A)=\sum_{j=1}^NV_j^*AV_j$ with $N\le\dim H_1\dim H_2$
-- statement:
--   Let $H_1,H_2$ be finite-dimensional Hilbert spaces and $T:B(H_1)\to B(H_2)$ completely positive. Then there are $N\le\dim(H_1)\dim(H_2)$ and operators $V_1,\dots,V_N:H_2\to H_1$ with
--   $$T(A)=\sum_{j=1}^NV_j^*AV_j\qquad(2.16)\quad\text{for all }A\in B(H_1).$$
--
--   Differences from the source:
--   - encoding: finite-dimensional Hilbert spaces H, K, … (p. 12: "we can choose H = C^d") → ℂ^n for a finite index type n (Fintype n); H ⊗ K = ℂ^(n × m); operators are matrices, V* is the conjugate transpose; reason: every finite-dimensional Hilbert space is unitarily isomorphic to some ℂ^n; same instances
-- source:
--   Keyl, Fundamentals of Quantum Information Theory, arXiv:quant-ph/0202122v1, Corollary 2.3.3, p. 21

import Mathlib
import Definitions.hex_88.hex_53.Def_KeylQIT_Channels_IsCompletelyPositive

open scoped Matrix

namespace KeylQIT.Channels

/-- **Corollary 2.3.3 (Kraus form)**, Keyl, arXiv:quant-ph/0202122v1, p. 21. Every completely
positive `T : B(H₁) → B(H₂)` can be written `T(A) = ∑_{j=1}^N V_j* A V_j` (2.16) with operators
`V_j : H₂ → H₁` and `N ≤ dim(H₁) dim(H₂)`. -/
theorem corollary_2_3_3 {n1 n2 : Type} [Fintype n1] [DecidableEq n1] [Fintype n2] [DecidableEq n2]
    (T : Matrix n1 n1 ℂ →ₗ[ℂ] Matrix n2 n2 ℂ) (hT : IsCompletelyPositive T) :
    ∃ (N : ℕ) (V : Fin N → Matrix n1 n2 ℂ),
      N ≤ Fintype.card n1 * Fintype.card n2 ∧
      ∀ A : Matrix n1 n1 ℂ, T A = ∑ j, (V j)ᴴ * A * V j := by sorry

end KeylQIT.Channels
