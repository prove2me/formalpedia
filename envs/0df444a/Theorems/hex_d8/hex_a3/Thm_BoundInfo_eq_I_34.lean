-- Prove2me | Theorems.hex_d8.hex_a3.Thm_BoundInfo_eq_I_34
-- name    : BoundInfo.eq_I_34
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T13:24:08.83001+00:00
-- url     : https://prove2.me/theorems/d8a37f08-5a90-5f6b-a4ea-937ade6774b9
-- title:
--   Eq. (I.34): the parity-coset criterion $(S_c^{(m)}-T_c^{(m)})^2>S_{-c}^{(m)}S_0^{(m)}$
-- statement:
--   For every $m\ge2$, $r\ge1$, $c\in\{1,2\}$ and $2\le\alpha\le5$: a word $d\in C_c$ lies in $G(C_c)$ exactly when it has a zero coordinate; and for the parity-coset filter $A_1=E_r(L_m)$, $A_2=B_1=E_r(C_c)$, $B_2=E_r(C_{-c})$ (I.31) on $n=mr$ copies of the Table II source, the strict GGK inequality holds iff $(S_c^{(m)}-T_c^{(m)})^2>S_{-c}^{(m)}S_0^{(m)}$.
--
--   Differences from the source:
--   - encoding: E_r repeats each coordinate r times (I.30) → repeatWord r u has coordinate k equal to u_{⌊k/r⌋}, words of length m * r; reason: the same map
--   - encoding: X, Y ∈ F₃, Eve's symbol ⊥ on the diagonal and (x, y) off it → ZMod 3 and Option (ZMod 3 × ZMod 3) with none = ⊥ (the diagonal symbols some (x, x) have probability zero); reason: relabelling; zero-probability symbols change no quantity
-- source:
--   Pauwels, Gisin, Renner, arXiv:2607.25838v2, Eq. (I.34) (parity-coset criterion), p. 18

import Mathlib
import Definitions.hex_8b.hex_bf.Def_BoundInfo_Horodecki

set_option autoImplicit false

open Classical

namespace BoundInfo

/-- Eq. (I.34), arXiv:2607.25838v2, p. 18: for `m ≥ 2`, `r ≥ 1`, `c ∈ {1, 2}`, a word
`d ∈ C_c` lies in `G(C_c)` exactly when it has a zero coordinate, and for the parity-coset filter
(I.31) `A₁ = E_r(L_m)`, `A₂ = B₁ = E_r(C_c)`, `B₂ = E_r(C_{−c})` on `n = mr` copies of the source
(I.1), the strict GGK inequality is equivalent to `(S_c^{(m)} − T_c^{(m)})² > S_{−c}^{(m)} S_0^{(m)}`. -/
theorem eq_I_34 (m r : ℕ) (hm : 2 ≤ m) (hr : 1 ≤ r) (c : ZMod 3) (hc : c = 1 ∨ c = 2)
    (α : ℝ) (h₂ : 2 ≤ α) (h₅ : α ≤ 5) :
    (∀ d ∈ residueClass m c, d ∈ goodSet (residueClass m c) ↔ ∃ i, d i = 0) ∧
    (GGKInequality (horSource α) (m * r) (repeatSet r (residueClass m 0))
        (repeatSet r (residueClass m c)) (repeatSet r (residueClass m c))
        (repeatSet r (residueClass m (-c))) ↔
      ParityCriterion α m r c) := by sorry

end BoundInfo
