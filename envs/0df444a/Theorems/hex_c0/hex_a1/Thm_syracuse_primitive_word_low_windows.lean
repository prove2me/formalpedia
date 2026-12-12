-- Prove2me | Theorems.hex_c0.hex_a1.Thm_syracuse_primitive_word_low_windows
-- name    : syracuse_primitive_word_low_windows
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-12T02:15:55.86034+00:00
-- url     : https://prove2.me/theorems/c0a1f9e4-e43f-5700-be1f-0a82dce5ea51
-- title:
--   Sliding windows through low vertices of primitive Syracuse words
-- statement:
--   Let $w$ be a word of $p$ positive integers, with sum $H$ and
--   $D=2^H-3^p>0$. Suppose that no proper rotation fixes $w$. Extend
--   the letters $e_i$ periodically, starting at zero. Put
--   $C(\varnothing)=0$ and $C(a\,v)=3^{|v|}+2^a C(v)$.
--   For the rotation $w^{(i)}$ starting at $i$, define
--   $$
--    G=\gcd(D,C(w)),\qquad K=D/G,\qquad X_i=C(w^{(i)})/G .
--   $$
--   All counts below use one lap $0\le b<p$.
--
--   For $0\le L\le p$ let $W_b$ be the length-$L$ cyclic factor at $b$
--   and $P_L$ the number of distinct such factors. Write
--   $$
--    E(b,j)=\sum_{i<j} e_{b+i},\qquad
--    Z(L,b,j)=2^{E(b,L)-E(b,j)+1}3^j\quad(0\le j\le L).
--   $$
--
--   1. For each $0<t<p$ let $g=\gcd(t,p)$, let $d$ count the positions
--      with $e_b\ne e_{b+t}$ and let $m$ count those with $W_b\ne W_{b+t}$.
--      Prove $P_L\le\max(g-L,0)+m$ and $m\le Ld$.
--   2. For any nonnegative integers $F,q$ with $F\le X_i$ for all $i$,
--      each of the following counts is at most $qP_L$.
--      * Starts $b$ with $X_{b+j}<F+qZ(L,b,j)$ for some $0\le j\le L$.
--      * Starts $b$ with $X_{b+j}<F+q2^{L+1}$ for some $0\le j\le L$.
--      * Cuts $b$ with $X_b<F+2q3^L$.
--   3. Assume also $2^H\le2\cdot3^p$. With $\ell=\lfloor\log_2 p\rfloor$
--      put
--      $$
--       B=\lceil\log_2 K\rceil+
--        \begin{cases}
--        \ell+25 & p<2^{23},\\
--        \ell+43 & 2^{23}\le p<2^{39},\\
--        177+76\ell & p\ge 2^{39}.
--        \end{cases}
--      $$
--      Prove there is one $0\le a<p$ with $p S_r\le rH$ for every
--      $0\le r\le p$, where $S_r=E(a,r)$, such that both of the
--      following estimates hold for every $L$.
--      * For every $F,q$ as above, at most $qP_L$ starts $b$ admit a
--        $0\le j\le L$ with $r=(b+j-a)\bmod p$ and
--        $2^B3^r<2^{S_r}(F+q Z(L,b,j))$.
--      * At most $P_L$ indices $0\le r<p$ satisfy
--        $2^B3^r<2^{S_r+1}3^L$.
--
--   The witness vertex can vary between occurrences of the same factor.
--   Each start counts only once. For $K=1$ the last test depends only
--   on the letters.
-- source:
--   Original theorem on sliding windows and ranks of the reduced numerator paths, syracuse_primitive_word_low_windows (Windows/Main.lean, lines 32–106, revision 09a52cac6dd6e01f46b0e4e06db692f01ad6c944). The motivating nondivisibility problem is https://prove2.me/theorems/0714131a-6f2d-5e4b-b7c4-9b8d7068aee9. The origin argument is also used at https://prove2.me/theorems/6cc52485-1282-5994-945c-286715b745a7. The uniform two-logarithm bound is https://prove2.me/theorems/4e77ff11-7a8f-5bb4-bcab-91d9a1e8d7a4.

import Mathlib
import Definitions.hex_86.hex_45.Def_syracuseOffsetMod

set_option autoImplicit false

theorem syracuse_primitive_word_low_windows (w : List ℕ)
    (hpositive : ∀ e ∈ w, 0 < e)
    (hprimitive : ∀ t : ℕ, 0 < t → t < w.length → w.rotate t ≠ w)
    (hgap : 3^w.length < 2^w.sum) :
    let p := w.length
    let H := w.sum
    let D := 2^H - 3^p
    let G := Nat.gcd D (syracuseAffineConstant w)
    let K := D / G
    let X := fun i : ℕ => syracuseAffineConstant (w.rotate i) / G
    let I := Finset.range p
    let count := fun V : ℕ → Prop => (@Finset.filter ℕ V (fun i => Classical.propDecidable (V i)) I).card
    let A := fun L b : ℕ => (w.rotate b).take L
    let P := fun L : ℕ => (I.image (A L)).card
    let E := fun b j : ℕ => ∑ i ∈ Finset.range j, w.getD ((b+i)%p) 0
    let Z := fun L b j : ℕ => 2^(E b L - E b j + 1) * 3^j
    (∀ L ≤ p, ∀ t : ℕ, 0 < t → t < p →
      let g := Nat.gcd t p
      let d := (I.filter fun i => w.getD (i%p) 0 ≠ w.getD ((i+t)%p) 0).card
      let m := (I.filter fun b => A L b ≠ A L (b+t)).card
      P L ≤ (g-L) + m ∧ m ≤ L*d) ∧
    (∀ L ≤ p, ∀ F q : ℕ, (∀ i, F ≤ X i) →
      count (fun b => ∃ j ∈ Finset.range (L+1),
        X (b+j) < F + q * Z L b j) ≤ q * P L ∧
      count (fun b => ∃ j ∈ Finset.range (L+1),
        X (b+j) < F + q * 2^(L+1)) ≤ q * P L ∧
      (I.filter (fun b => X b < F + q * (2 * 3^L))).card ≤ q * P L) ∧
    (2^H ≤ 2 * 3^p →
      let l := Nat.log 2 p
      let B := Nat.clog 2 K + (if p < 2^23 then l+25 else if p < 2^39 then l+43 else 177+76*l)
      ∃ a < p,
        let S := fun r : ℕ => ((w.rotate a).take r).sum
        (∀ r ≤ p, p*S r ≤ r*H) ∧
        ∀ L ≤ p,
          (∀ F q : ℕ, (∀ i, F ≤ X i) →
            count (fun b => ∃ j ∈ Finset.range (L+1),
              let r := (b+j+p-a)%p
              2^B * 3^r < 2^S r * (F + q * Z L b j)) ≤ q * P L) ∧
          (I.filter (fun r => 2^B * 3^r < 2^(S r+1) * 3^L)).card ≤ P L) := by sorry
