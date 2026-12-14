-- Prove2me | Theorems.hex_80.hex_15.Thm_ZSZLPCodes_theorem_D_3
-- name    : ZSZLPCodes.theorem_D_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:34:13.206112+00:00
-- url     : https://prove2.me/theorems/80159fd7-46d4-535f-92c6-7e7018aca35a
-- title:
--   Theorem D.3 — abelian syzygies give a nontrivial logical, so $d(Q(a,b,c,d))\le\max\{\mathrm{wt}(a)+\mathrm{wt}(b),\mathrm{wt}(c)+\mathrm{wt}(d)\}$
-- statement:
--   Let $G$ be a finite abelian group, $R=\mathbb F_2[G]$, and $a,b,c,d\in R$ not all zero; let $Q(a,b,c,d)$ be the CSS code (1) with $A,B,C,D$ the regular representations of $a,b,c,d$.
--
--   1. At least one of the four abelian syzygies is a nontrivial logical operator of $Q(a,b,c,d)$: $x_1=(d,c,0,0,0)$ or $x_2=(0,0,d,c,0)$ lies in $\ker H_Z\setminus\mathrm{rs}\,H_X$ (a nontrivial $\bar X$), or $z_1=(b,0,a,0,0)$ or $z_2=(0,b,0,a,0)$ lies in $\ker H_X\setminus\mathrm{rs}\,H_Z$ (a nontrivial $\bar Z$). Here a vector of ring elements is the binary vector of their coefficients, block by block; these are the vectors the paper denotes by the ring rows $(\bar d\ \bar c\ 0\ 0\ 0)$, $(0\ 0\ \bar d\ \bar c\ 0)$, $(\bar b\ 0\ \bar a\ 0\ 0)$, $(0\ \bar b\ 0\ \bar a\ 0)$.
--   2. Consequently $d(Q(a,b,c,d))=\min(d_X,d_Z)\le\max\{\mathrm{wt}(a)+\mathrm{wt}(b),\ \mathrm{wt}(c)+\mathrm{wt}(d)\}$.
--   3. In particular, for every $w$, if $\mathrm{wt}(a),\mathrm{wt}(b),\mathrm{wt}(c),\mathrm{wt}(d)\le w$ then $d(Q(a,b,c,d))\le2w$.
--
--   Differences from the source:
--   - reading: the ring rows x1 = (d̄ c̄ 0 0 0), x2 = (0 0 d̄ c̄ 0), z1 = (b̄ 0 ā 0 0), z2 = (0 b̄ 0 ā 0) of (99)–(100) → the binary vectors (d, c, 0, 0, 0), (0, 0, d, c, 0), (b, 0, a, 0, 0), (0, b, 0, a, 0) under v ↔ Σ_g v_g g; reason: the rows are protomatrix rows: App. C.4 (p. 56) says the rows of L[p] correspond to p̄ g; the literal coefficient vector of (d̄, c̄, 0, 0, 0) is not in ker H_Z for general abelian G
--   - encoding: nontrivial logical operator; d(Q) = min(d_X, d_Z) → IsXLogical / IsZLogical (ker \ rs); cssDistance in ℕ∞; reason: Lean convention; no junk value 0
--   - reading: d(Q) ≤ 2w = O(1) → d(Q) ≤ 2w for every natural w; reason: O(1) only remarks that the bound is independent of |G|
-- source:
--   Yifan Hong, Quantum LDPC codes with design rate 1/5 and good performance below 1000 physical qubits, arXiv:2607.27644v1, Theorem D.3, p. 61

import Mathlib
import Definitions.hex_21.hex_25.Def_ZSZLPCodes_GroupAlgebra
import Definitions.hex_74.hex_2d.Def_ZSZLPCodes_BinaryCodes
import Definitions.hex_97.hex_71.Def_ZSZLPCodes_QAbelian

namespace ZSZLPCodes

/-- Theorem D.3 (arXiv:2607.27644v1, p. 61): for a finite abelian group `G` and
`a, b, c, d ∈ F₂[G]` not all zero, (i) at least one of the four abelian syzygies
`x1 = (d, c, 0, 0, 0)`, `x2 = (0, 0, d, c, 0)` (nontrivial `X̄`: in `ker H_Z \ rs H_X`) or
`z1 = (b, 0, a, 0, 0)`, `z2 = (0, b, 0, a, 0)` (nontrivial `Z̄`: in `ker H_X \ rs H_Z`) of
`Q(a, b, c, d)` is a nontrivial logical operator (these are the binary vectors that the paper's
ring rows `(d̄ c̄ 0 0 0), …, (0 b̄ 0 ā 0)` denote under `v ↔ Σ_g v_g g`); (ii) consequently
`d(Q(a, b, c, d)) ≤ max{wt(a) + wt(b), wt(c) + wt(d)}`; (iii) in particular, if
`wt(a), wt(b), wt(c), wt(d) ≤ w` then `d(Q(a, b, c, d)) ≤ 2w`. -/
theorem theorem_D_3 {G : Type*} [CommGroup G] [Fintype G] (a b c d : GA G)
    (h : ¬(a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0)) :
    (IsXLogical (abelianHX a b c d) (abelianHZ a b c d) (blockVec ![d, c, 0, 0, 0]) ∨
        IsXLogical (abelianHX a b c d) (abelianHZ a b c d) (blockVec ![0, 0, d, c, 0]) ∨
        IsZLogical (abelianHX a b c d) (abelianHZ a b c d) (blockVec ![b, 0, a, 0, 0]) ∨
        IsZLogical (abelianHX a b c d) (abelianHZ a b c d) (blockVec ![0, b, 0, a, 0])) ∧
      cssDistance (abelianHX a b c d) (abelianHZ a b c d) ≤
        ((max (wt a + wt b) (wt c + wt d) : ℕ) : ℕ∞) ∧
      ∀ w : ℕ, wt a ≤ w → wt b ≤ w → wt c ≤ w → wt d ≤ w →
        cssDistance (abelianHX a b c d) (abelianHZ a b c d) ≤ ((2 * w : ℕ) : ℕ∞) := by sorry

end ZSZLPCodes
