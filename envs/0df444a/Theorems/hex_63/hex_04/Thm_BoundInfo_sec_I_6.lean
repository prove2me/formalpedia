-- Prove2me | Theorems.hex_63.hex_04.Thm_BoundInfo_sec_I_6
-- name    : BoundInfo.sec_I_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T13:23:48.756913+00:00
-- url     : https://prove2.me/theorems/63047731-8c21-5a64-a73c-c3ca07fbc528
-- title:
--   Sec. I.6: the finite-block certificates of the parity-coset criterion
-- statement:
--   The criterion (I.34) holds for $\alpha=\frac{18}5$ with $(m,r)=(5,3)$, $c=1$; for $\alpha=\frac72$ with $(6,4)$, $c=2$; for $\alpha=\frac{16}5$ with $(119,10)$, $c=1$; and fails for the other value of $c$ in these three cases. It also holds with $c=1$ for $(5,2)$ at $\alpha=4$ and for $(5,1)$ at $\alpha=\frac92$ and $\alpha=5$. The two-copy filter of Sec. I.4 is the member $(m,r)=(2,1)$, $c=1$: $E_1(L_2)=L$, $E_1(C_1)=L+e$ and $E_1(C_2)=L+2e$.
--
--   Differences from the source:
--   - reading: (m, r, n) = (5, 3, 15), (6, 4, 24), (119, 10, 1190), (5, 2, 10), (5, 1, 5), (2, 1, 2) → ParityCriterion α m r c with the blocklength n = m r implicit; reason: the paper's n is mr (the brief's reading)
--   - reading: 'the two-copy filter is the member (2, 1, 2) with c = 1, since L₂ = L and C₁ = L + e' → repeatSet 1 of L₂, C₁, C₂ equals L, L + e, L + 2e; reason: membership means all three filter sets coincide; B₂ = E₁(C₂) = L + 2e is included
-- source:
--   Pauwels, Gisin, Renner, arXiv:2607.25838v2, Sec. I.6 (finite-block certificates), p. 20

import Mathlib
import Definitions.hex_8b.hex_bf.Def_BoundInfo_Horodecki

set_option autoImplicit false

open Classical

namespace BoundInfo

/-- Sec. I.6 (finite-block certificates), arXiv:2607.25838v2, p. 20: the criterion (I.34) holds
for `α = 18/5` with `(m, r) = (5, 3)`, `c = 1`; for `α = 7/2` with `(6, 4)`, `c = 2`; for
`α = 16/5` with `(119, 10)`, `c = 1`; and fails for the other value of `c` in these three cases.
For `α ≥ 4`, `(5, 2)` at `α = 4` and `(5, 1)` at `α = 9/2` and `α = 5`, with `c = 1`, also satisfy
it. The two-copy filter of Sec. I.4 is the member `(m, r) = (2, 1)`, `c = 1`:
`E₁(L₂) = L`, `E₁(C₁) = L + e`, `E₁(C₂) = L + 2e`. -/
theorem sec_I_6 :
    ParityCriterion (18 / 5) 5 3 1 ∧ ¬ ParityCriterion (18 / 5) 5 3 2 ∧
    ParityCriterion (7 / 2) 6 4 2 ∧ ¬ ParityCriterion (7 / 2) 6 4 1 ∧
    ParityCriterion (16 / 5) 119 10 1 ∧ ¬ ParityCriterion (16 / 5) 119 10 2 ∧
    ParityCriterion 4 5 2 1 ∧ ParityCriterion (9 / 2) 5 1 1 ∧ ParityCriterion 5 5 1 1 ∧
    repeatSet 1 (residueClass 2 0) = twoCopyL ∧
    repeatSet 1 (residueClass 2 1) = twoCopyShift 1 ∧
    repeatSet 1 (residueClass 2 2) = twoCopyShift 2 := by sorry

end BoundInfo
