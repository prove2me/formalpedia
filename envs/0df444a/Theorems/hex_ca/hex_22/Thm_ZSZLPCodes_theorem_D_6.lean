-- Prove2me | Theorems.hex_ca.hex_22.Thm_ZSZLPCodes_theorem_D_6
-- name    : ZSZLPCodes.theorem_D_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:34:23.549525+00:00
-- url     : https://prove2.me/theorems/ca2231be-936d-55fc-99da-ea07919b1df1
-- title:
--   Theorem D.6 — the trivial automorphism fold has a weight-3 logical pair, so $d_X,d_Z\le3$
-- statement:
--   Let $G$ be any finite group of order $\ell$, $R=\mathbb F_2[G]$ and $a,b\in R$. Set $c=\bar a$, $d=\bar b$ and let $Q(a,b,\bar a,\bar b)$ be the code (1) with $A=L[a]$, $B=L[b]$, $C=R[\bar a]$, $D=R[\bar b]$. The weight-3 vector
--   $$\lambda=(1,\ 0,\ 0,\ 1,\ 1)$$
--   (the identity element of $G$ in data blocks $Q_1,Q_4,Q_5$) is both a nontrivial logical $\bar X$ ($\lambda\in\ker H_Z\setminus\mathrm{rs}\,H_X$) and a nontrivial logical $\bar Z$ ($\lambda\in\ker H_X\setminus\mathrm{rs}\,H_Z$). Consequently $d_X(Q(a,b,\bar a,\bar b))\le3$ and $d_Z(Q(a,b,\bar a,\bar b))\le3$.
--
--   Differences from the source:
--   - encoding: λ = (1 0 0 1 1) → blockVec with the identity element in blocks Q1, Q4, Q5; its weight 3 is a clause; reason: 1̄ = 1, so the row and column readings agree
--   - encoding: d_X, d_Z → xDistance, zDistance in ℕ∞; reason: Lean convention; no junk value 0
-- source:
--   Yifan Hong, Quantum LDPC codes with design rate 1/5 and good performance below 1000 physical qubits, arXiv:2607.27644v1, Theorem D.6, p. 66

import Mathlib
import Definitions.hex_21.hex_25.Def_ZSZLPCodes_GroupAlgebra
import Definitions.hex_74.hex_2d.Def_ZSZLPCodes_BinaryCodes
import Definitions.hex_2c.hex_1d.Def_ZSZLPCodes_LPCode

namespace ZSZLPCodes

/-- Theorem D.6 (arXiv:2607.27644v1, p. 66): for any finite group `G` and any `a, b ∈ F₂[G]`, the
code `Q(a, b, ā, b̄)` of (1) with `A = L[a], B = L[b], C = R[ā], D = R[b̄]` has the weight-3 vector
`λ = (1, 0, 0, 1, 1)` (the identity element in blocks `Q1, Q4, Q5`) as both a nontrivial logical
`X̄` (`λ ∈ ker H_Z \ rs H_X`) and a nontrivial logical `Z̄` (`λ ∈ ker H_X \ rs H_Z`); consequently
`d_X ≤ 3` and `d_Z ≤ 3`. -/
theorem theorem_D_6 {G : Type*} [Group G] [Fintype G] (a b : GA G) :
    hammingNorm (blockVec ![MonoidAlgebra.single (1 : G) (1 : ZMod 2), 0, 0,
        MonoidAlgebra.single 1 1, MonoidAlgebra.single 1 1]) = 3 ∧
      IsXLogical (lpHX a b (antipode a) (antipode b)) (lpHZ a b (antipode a) (antipode b))
        (blockVec ![MonoidAlgebra.single 1 1, 0, 0, MonoidAlgebra.single 1 1,
          MonoidAlgebra.single 1 1]) ∧
      IsZLogical (lpHX a b (antipode a) (antipode b)) (lpHZ a b (antipode a) (antipode b))
        (blockVec ![MonoidAlgebra.single 1 1, 0, 0, MonoidAlgebra.single 1 1,
          MonoidAlgebra.single 1 1]) ∧
      xDistance (lpHX a b (antipode a) (antipode b)) (lpHZ a b (antipode a) (antipode b)) ≤ 3 ∧
      zDistance (lpHX a b (antipode a) (antipode b)) (lpHZ a b (antipode a) (antipode b)) ≤ 3 := by sorry

end ZSZLPCodes
