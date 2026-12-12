-- Prove2me | Theorems.hex_6c.hex_c5.Thm_syracuse_primitive_word_exceptional_columns
-- name    : syracuse_primitive_word_exceptional_columns
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-12T01:44:38.625483+00:00
-- url     : https://prove2.me/theorems/6cc52485-1282-5994-945c-286715b745a7
-- title:
--   Exceptional columns and prefix sums of primitive Syracuse words
-- statement:
--   Let $w$ be a word of $p$ positive integers of sum $H$. Assume no
--   proper rotation fixes it and
--   $$
--    3^p<2^H\le 2\cdot3^p.
--   $$
--   Extend the letters $e_i$ periodically, starting at index zero. Write
--   $C(\varnothing)=0$, $C(a\,v)=3^{|v|}+2^a C(v)$,
--   $D=2^H-3^p$ and $K=D/\gcd(D,C(w))$. With $q=\lfloor\log_2 p\rfloor$ put
--   $$
--    B=\lceil\log_2 K\rceil+
--    \begin{cases}
--    q+25 & p<2^{23},\\
--    q+43 & 2^{23}\le p<2^{39},\\
--    177+76q & p\ge 2^{39}.
--    \end{cases}
--   $$
--
--   Prove that there is a single cut $0\le a<p$ at which the sums
--   $S_j=\sum_{b<j} e_{a+b}$ satisfy $pS_j\le jH$ for $0\le j\le p$,
--   with the following properties for **every** proper positive divisor $g$ of $p$.
--
--   Group the letters from this cut in columns. Column $i$, for $0\le i<g$,
--   has representatives $u=i+kg<p$ with $k\ge0$, carrying letters $e_{a+u}$.
--   Let $J$ be the set of columns with at least two different letters,
--   and $r=|J|$. Say that $n\le g$ columns preceding $i$ are common if
--   none of $(i-n+j)\bmod g$, $0\le j<n$, lies in $J$.
--
--   1. $J$ is nonempty. Whenever $0\le t<p$ and $\gcd(t,p)=g$, at least
--      $2r$ of the $p$ positions change under translation by $t$.
--   2. For integers $200\le m\le316$ and $L\ge0$, suppose every $i\in J$
--      admits two distinct representatives $u=i+kg$ satisfying
--      $317kg+mi\le200S_u+L$. Then
--      $$
--        (317-m)gm^r\le(317^r-m^r)(200B+L+m-200).
--      $$
--   3. If $r\le12$ and a nonnegative integer $W$ satisfies
--      $300j\le200S_j+W$ at both $j=i,i+g$ for each $i\in J$, then
--      $g<200B+W+100$.
--   4. If $0\le v\le g$ and some $g-v$ consecutive columns are common
--      cyclically, then $83g+317\le200B+317v$.
--   5. If $n$ columns preceding $i$ are common and two distinct representatives
--      $u$ of $i$ satisfy $uH\le p(S_u+Z)$ for a nonnegative integer $Z$,
--      then $2\cdot3^n\le 2^{B+Z}$.
--
--   The denominator-one case gives necessary conditions on any integral
--   candidate in the [modular return problem](https://prove2.me/theorems/0714131a-6f2d-5e4b-b7c4-9b8d7068aee9).
--   The hypotheses here impose no fixed bound on the letters.
-- source:
--   Original theorem on repeated columns and reduced denominators, syracuse_primitive_word_exceptional_columns (Columns/Main.lean, lines 61–119, revision 7dedc40130d4079622178db23f0bd3da2554af8f). The motivating nondivisibility problem is https://prove2.me/theorems/0714131a-6f2d-5e4b-b7c4-9b8d7068aee9. The uniform two-logarithm bound is https://prove2.me/theorems/4e77ff11-7a8f-5bb4-bcab-91d9a1e8d7a4.

import Mathlib
import Definitions.hex_86.hex_45.Def_syracuseOffsetMod

set_option autoImplicit false

theorem syracuse_primitive_word_exceptional_columns (w : List ℕ)
    (hpositive : ∀ e ∈ w, 0 < e)
    (hprimitive : ∀ t : ℕ, 0 < t → t < w.length → w.rotate t ≠ w)
    (hgap : 3^w.length < 2^w.sum)
    (hstrip : 2^w.sum ≤ 2 * 3^w.length) :
    let p := w.length
    let H := w.sum
    let D := 2^H - 3^p
    let K := D / Nat.gcd D (syracuseAffineConstant w)
    let q := Nat.log 2 p
    let B := Nat.clog 2 K + (if p < 2^23 then q+25 else if p < 2^39 then q+43 else 177+76*q)
    ∃ a < p,
      let S := fun j : ℕ => ((w.rotate a).take j).sum
      (∀ j ≤ p, p*S j ≤ j*H) ∧
      ∀ g : ℕ, 0 < g → g < p → g ∣ p →
        let J := (Finset.range g).filter fun i =>
          ∃ k ∈ Finset.range p, i+k*g < p ∧
            w.getD ((a+(i+k*g))%p) 0 ≠ w.getD ((a+i)%p) 0
        let r := J.card
        J.Nonempty ∧
        (∀ t : ℕ, t < p → Nat.gcd t p = g →
          2*r ≤ ((Finset.range p).filter fun i =>
            w.getD (i%p) 0 ≠ w.getD ((i+t)%p) 0).card) ∧
        (∀ m L : ℕ, 200 ≤ m → m ≤ 316 →
          (∀ i ∈ J, ∃ k l : ℕ, k ≠ l ∧ i+k*g < p ∧ i+l*g < p ∧
            317*(k*g) + m*i ≤ 200*S (i+k*g) + L ∧
            317*(l*g) + m*i ≤ 200*S (i+l*g) + L) →
          (317-m)*g*m^r ≤ (317^r-m^r)*(200*B+L+m-200)) ∧
        (∀ W : ℕ, r ≤ 12 →
          (∀ i ∈ J, 300*i ≤ 200*S i + W ∧ 300*(i+g) ≤ 200*S (i+g) + W) →
          g < 200*B+W+100) ∧
        (∀ v : ℕ, v ≤ g → (∃ i < g, ∀ j < g-v, (i+g-(g-v)+j)%g ∉ J) →
          83*g+317 ≤ 200*B+317*v) ∧
        (∀ i n k l Z : ℕ, i < g → n ≤ g → i+k*g < p → i+l*g < p → k ≠ l →
          (∀ j < n, (i+g-n+j)%g ∉ J) →
          (i+k*g)*H ≤ p*(S (i+k*g)+Z) → (i+l*g)*H ≤ p*(S (i+l*g)+Z) →
          2 * 3^n ≤ 2^(B+Z)) := by sorry
