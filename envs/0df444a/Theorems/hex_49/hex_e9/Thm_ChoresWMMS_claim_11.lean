-- Prove2me | Theorems.hex_49.hex_e9.Thm_ChoresWMMS_claim_11
-- name    : ChoresWMMS.claim_11
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:52:38.437342+00:00
-- url     : https://prove2.me/theorems/49e9b78e-c598-568f-88b2-9965a57202a4
-- title:
--   Claim 11 — rescaling weights and costs preserves α-WMMS bounds (both directions)
-- statement:
--   For every valid instance $I_2$, let $I_3$ divide every weight by $\sum_l w_l$ and agent $i$'s costs by $v_i(M)$. For every $\alpha\ge1$, allocation $A$ and agent $i$: $v'_i(A_i)\le\alpha\,\mathrm{WMMS}_i(I_3)$ if and only if $v_i(A_i)\le\alpha\,\mathrm{WMMS}_i(I_2)$.
--
--   Differences from the source:
--   - generalization: I_2 satisfies properties (1)-(2) → any valid instance; reason: rescaling argument needs neither property; the paper's I_2 is a special case
--   - encoding: agent i's costs are divided by v_i(M) (undefined when v_i(M) = 0) → Lean division, x / 0 = 0: when v_i(M) = 0 the rescaled costs of i are 0; reason: both sides of the equivalence then hold trivially (all of i's costs are 0); no instance where the paper's step is defined changes
--   - encoding: agents a_1..a_n and items e_1..e_m; an allocation is an n-partition of M → a nonempty finite agent type N and a finite item type M; an allocation is a map A : M → N with bundles A_j = A⁻¹(j); reason: the same complete partitions with empty bundles allowed; the paper's N is nonempty
-- source:
--   arXiv:2510.06581v2, Claim 11 (proof of Theorem 1), p. 27

import Definitions.hex_e1.hex_81.Def_ChoresWMMS_Canonical

namespace ChoresWMMS

/-- Claim 11 (arXiv:2510.06581v2, p. 27): rescaling the weights by `∑_l w_l` and agent `i`'s
costs by `v_i(M)` (`I₂ → I₃`) preserves α-WMMS bounds in both directions:
`v'_i(A_i) ≤ α WMMS_i(I₃) ↔ v_i(A_i) ≤ α WMMS_i(I₂)`. -/
theorem claim_11 {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M]
    [DecidableEq M] (I : Instance N M) (hI : I.Valid) (α : ℝ) (hα : 1 ≤ α)
    (A : M → N) (i : N) :
    (rescale I).cost i (bundle A i) ≤ α * WMMS (rescale I) i ↔
      I.cost i (bundle A i) ≤ α * WMMS I i := by sorry

end ChoresWMMS
