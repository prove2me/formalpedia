-- Prove2me | Theorems.hex_ad.hex_7e.Thm_OrderTrotter_lemma_9
-- name    : OrderTrotter.lemma_9
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:30:25.894489+00:00
-- url     : https://prove2.me/theorems/ad7e6fb9-dac5-56a5-95f5-a137fc4b13aa
-- title:
--   Lemma 9: every nondegenerate nested commutator of $H_j,\dots,H_{j+p}$ is $0$ or $\pm[H_j,[H_{j+1},\dots,[H_{j+p-1},H_{j+p}]]]$
-- statement:
--   Let $X_0,\dots,X_p$ be elements of a ring such that $X_a$ and $X_b$ commute whenever $|a-b|\ge2$ (for instance the chain terms $H_j,\dots,H_{j+p}$). Then for every permutation $\sigma$ of $\{0,\dots,p\}$ the nondegenerate nested commutator $[X_{\sigma(0)},[X_{\sigma(1)},\dots,[X_{\sigma(p-1)},X_{\sigma(p)}]]]$ equals $0$, $C$ or $-C$, where $C=[X_0,[X_1,\dots,[X_{p-1},X_p]]]$.
--
--   Differences from the source:
--   - generalization: the chain terms H_j, …, H_{j+p} → elements X_0, …, X_p of any ring with X_a X_b = X_b X_a for |a − b| ≥ 2; reason: the chain terms satisfy this (disjoint supports); the proof uses only these relations
-- source:
--   Liu, Wei, Foss-Feig, Gorshkov and Childs, arXiv:2610.03672v1, Lemma 9, p. 23

import Mathlib
import Definitions.hex_d2.hex_91.Def_OrderTrotter_Commutator

set_option autoImplicit false

namespace OrderTrotter

/-- Lemma 9 (arXiv:2610.03672v1, p. 23), for elements `X_0, …, X_p` of any ring such that
`X_a` and `X_b` commute whenever `|a − b| ≥ 2` (the chain terms `H_j, …, H_{j+p}`): every
nondegenerate nested commutator (each `X_a` exactly once, in the order given by a permutation
`σ`) is `0` or `±[X_0, [X_1, …, [X_{p−1}, X_p]]]`. -/
theorem lemma_9 {R : Type*} [Ring R] (p : ℕ) (X : Fin (p + 1) → R)
    (hX : ∀ a b : Fin (p + 1), (a : ℕ) + 2 ≤ b → Commute (X a) (X b))
    (σ : Equiv.Perm (Fin (p + 1))) :
    nestedComm (X ∘ σ) = 0 ∨ nestedComm (X ∘ σ) = nestedComm X ∨
      nestedComm (X ∘ σ) = -nestedComm X := by sorry

end OrderTrotter
