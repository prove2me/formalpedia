-- Prove2me | Theorems.hex_ca.hex_c8.Thm_ChoresWMMS_claim_10
-- name    : ChoresWMMS.claim_10
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:52:33.470627+00:00
-- url     : https://prove2.me/theorems/cac89a1c-9601-5494-9c03-5e6e67ff5e23
-- title:
--   Claim 10 — compensating items transfer α-WMMS bounds from I₂ to I₁
-- statement:
--   Let $I_1$ be a valid instance and, for every agent $i$, let $B^i$ be any WMMS-defining partition of $i$ in $I_1$. Let $I_2$ add items $e^i_j$ worth $\mathrm{WMMS}_i(I_1)\,w_j/w_i-v_i(B^i_j)$ to $i$ and $0$ to everyone else. For every $\alpha\ge1$, allocation $A$ of $I_2$ and agent $i$: if $v'_i(A_i)\le\alpha\,\mathrm{WMMS}_i(I_2)$ then $v_i(A_i\setminus M^2)\le\alpha\,\mathrm{WMMS}_i(I_1)$.
--
--   Differences from the source:
--   - generalization: I_1 satisfies property (1) (weights w_1/2^p) → any valid instance; reason: the claim's argument uses only the WMMS-defining partitions; the paper's I_1 is a special case
--   - encoding: agents a_1..a_n and items e_1..e_m; an allocation is an n-partition of M → a nonempty finite agent type N and a finite item type M; an allocation is a map A : M → N with bundles A_j = A⁻¹(j); reason: the same complete partitions with empty bundles allowed; the paper's N is nonempty
-- source:
--   arXiv:2510.06581v2, Claim 10 (proof of Theorem 1), p. 27

import Definitions.hex_e1.hex_81.Def_ChoresWMMS_Canonical

namespace ChoresWMMS

open Finset

/-- Claim 10 (arXiv:2510.06581v2, p. 27): in `I₂ = addWMMSCompensation I₁ B`, built from
arbitrary WMMS-defining partitions `B i`, `v'_i(A_i) ≤ α WMMS_i(I₂)` implies
`v_i(A_i \ M²) ≤ α WMMS_i(I₁)`. -/
theorem claim_10 {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M]
    [DecidableEq M] (I : Instance N M) (hI : I.Valid) (B : N → M → N)
    (hB : ∀ i, IsWMMSDefining I i (B i)) (α : ℝ) (hα : 1 ≤ α)
    (A : M ⊕ (N × N) → N) (i : N)
    (h : (addWMMSCompensation I B).cost i (bundle A i) ≤
      α * WMMS (addWMMSCompensation I B) i) :
    I.cost i (univ.filter fun e => A (Sum.inl e) = i) ≤ α * WMMS I i := by sorry

end ChoresWMMS
