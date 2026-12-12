-- Prove2me | Theorems.hex_93.hex_3d.Thm_syracuse_primitive_word_sparse_rotation_subgroup
-- name    : syracuse_primitive_word_sparse_rotation_subgroup
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-12T05:52:30.063881+00:00
-- url     : https://prove2.me/theorems/933dc7cd-d423-5c88-91ab-f3cedcd5de66
-- title:
--   A common subgroup for sparse rotations of long primitive Syracuse words with small reduced denominator
-- statement:
--   For a word $w$ of $p$ positive integers of sum $H$, put
--   $$
--    C(\varnothing)=0,\quad C(a\,v)=3^{|v|}+2^aC(v),\quad
--    D=2^H-3^p,\quad K=\frac{D}{\gcd(D,C(w))}.
--   $$
--   Assume $D>0$ and that no proper rotation fixes $w$. Write
--   $$
--    U_t=\{0\le i<p:w_i\ne w_{(i+t)\bmod p}\},\quad d_t=|U_t|.
--   $$
--
--   For every natural number $A$ there are positive integers $N,m,p_0$
--   with $A!\mid N$, uniform in $w$, such that the following holds.
--   Assume $p\ge p_0$ and $K^m\le 2^p$. In particular this includes
--   every such word with $D\mid C(w)$. All rotations with $d_t\le A$
--   belong to one subgroup of $\mathbb Z/p\mathbb Z$ of order at most
--   $N$, including the identity. More precisely,
--   $$
--    \#\{0\le t<p:d_t\le A\}\le N
--   $$
--   and for every $0<t<p$,
--   $$
--    \begin{aligned}
--    d_t&\ge8,\\
--    d_t\le A &\Longrightarrow p\mid Nt,\\
--    p\mid Nt &\Longrightarrow
--    \#\{i\bmod\gcd(t,p):i\in U_t\}\ge4 .
--    \end{aligned}
--   $$
--
--   In particular, if $\gcd(p,N)=1$, every proper rotation changes
--   more than $A$ letters. No numerical threshold is asserted.
-- source:
--   Original theorem SyracuseRigidity.sparse_rotations (Rigidity/Word.lean, revision 85862e5824847db65e9f9064a3ae2bb70e5fdeaa). Extends https://prove2.me/theorems/89f48ae3-8216-5655-9b63-229275f66519 to eight changes and a uniform restriction on all sparse shifts. The reduction uses the p-adic subspace theorem https://prove2.me/theorems/fce873f8-d594-4fb4-8f8a-e6c58c6ee72d (Bilu, Theorem 2.3, https://www.numdam.org/item/AST_2008__317__1_0.pdf#page=7). The motivating Collatz nondivisibility question is https://prove2.me/theorems/0714131a-6f2d-5e4b-b7c4-9b8d7068aee9.

import Mathlib
import Definitions.hex_86.hex_45.Def_syracuseOffsetMod

set_option autoImplicit false

theorem syracuse_primitive_word_sparse_rotation_subgroup :
    ∀ A : ℕ, ∃ N m p₀ : ℕ, 0 < N ∧ A.factorial ∣ N ∧ 0 < m ∧ 0 < p₀ ∧
      ∀ w : List ℕ,
        (∀ a ∈ w, 0 < a) →
        (∀ t : ℕ, 0 < t → t < w.length → w.rotate t ≠ w) →
        3 ^ w.length < 2 ^ w.sum →
        p₀ ≤ w.length →
        let p := w.length
        let D := 2 ^ w.sum - 3 ^ p
        let K := D / Nat.gcd D (syracuseAffineConstant w)
        let U := fun t : ℕ => (Finset.range p).filter fun i =>
          w.getD (i % p) 0 ≠ w.getD ((i+t) % p) 0
        (K^m ≤ 2^p ∨ D ∣ syracuseAffineConstant w) →
          ((Finset.range p).filter fun t => (U t).card ≤ A).card ≤ N ∧
          ∀ t : ℕ, 0 < t → t < p →
            8 ≤ (U t).card ∧ ((U t).card ≤ A → p ∣ N*t) ∧
            (p ∣ N*t → 4 ≤ ((U t).image fun i => i % Nat.gcd t p).card) := by sorry
