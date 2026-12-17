-- Prove2me | Theorems.hex_aa.hex_d5.Thm_QSpeedupDepth_claim_7_5
-- name    : QSpeedupDepth.claim_7_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:26:09.850758+00:00
-- url     : https://prove2.me/theorems/aad56e0e-53ba-5e7b-a2e7-313e764cafc9
-- title:
--   Claim 7.5 (p. 25): some i has Pr_{S∼D}[i ∈ S] ≥ dist_D(x,A)²/(t·d_Tal(x,A)²)
-- statement:
--   For all $N\ge1$, $t$, every probability distribution $D$ on subsets of $[N]$ of size $\le t$, every $x$ and every nonempty $A\subseteq\{0,1\}^N$, some $i\in[N]$ has $\Pr_{S\sim D}[i\in S]\ge\mathrm{dist}_D(x,A)^2/(t\cdot d_{\mathrm{Tal}}(x,A)^2)$.
--
--   Differences from the source:
--   - encoding: any set A → A nonempty; reason: distances to ∅ are undefined in the paper (min over ∅)
--   - encoding: the quotient when d_Tal(x, A) = 0 → Lean's x/0 = 0; reason: d_Tal(x, A) = 0 only when x ∈ A, where dist_D(x, A) = 0 too
--   - encoding: [N] → N ≥ 1; reason: a statement about some i ∈ [N]
-- source:
--   arXiv:2608.19158v1, Claim 7.5, p. 25

import Mathlib
import Definitions.hex_cf.hex_f1.Def_QSpeedupDepth_QueryModel
import Definitions.hex_5c.hex_0e.Def_QSpeedupDepth_Distances

set_option autoImplicit false

namespace QSpeedupDepth

/-- **Claim 7.5** (arXiv:2608.19158v1, p. 25). For a distribution `D` on subsets of `[N]` of size
`≤ t`, an input `x` and a nonempty `A ⊆ {0,1}^N`, some `i ∈ [N]` has
`Pr_{S∼D}[i ∈ S] ≥ dist_D(x, A)² / (t · d_Tal(x, A)²)`. -/
theorem claim_7_5 : ∀ (N t : ℕ), 1 ≤ N → ∀ D : SetDist N, IsSetDist D → SupportedLE D t →
    ∀ (x : Cube N) (A : Set (Cube N)), A.Nonempty →
      ∃ i : Fin N, distDSet D x A ^ 2 / (t * dTal x A ^ 2) ≤ prS D (fun S => i ∈ S) := by sorry

end QSpeedupDepth
