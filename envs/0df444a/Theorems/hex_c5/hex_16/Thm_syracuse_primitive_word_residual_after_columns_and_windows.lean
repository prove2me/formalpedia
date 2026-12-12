-- Prove2me | Theorems.hex_c5.hex_16.Thm_syracuse_primitive_word_residual_after_columns_and_windows
-- name    : syracuse_primitive_word_residual_after_columns_and_windows
-- status  : Open
-- author  : @FormallyCorrect
-- created : 2026-12-12T03:37:02.165484+00:00
-- url     : https://prove2.me/theorems/c5165ca2-07b5-56fc-8041-9210b9ca94e5
-- title:
--   Nondivisibility for primitive Syracuse words passing the return, column and window tests
-- statement:
--   Let $w$ have $p$ positive integer letters and sum $H$, with no
--   invariance under a shift $0<t<p$. Put $e_i=w_{i\bmod p}$,
--   $F=6{,}148{,}849{,}664$, $h=\#\{0\le i<p:e_i\ge2\}$ and
--   $\Lambda=H\ln 2-p\ln 3$. Assume
--   $$
--    D=2^H-3^p>0,\qquad C(\varnothing)=0,\qquad C(a\,v)=3^{|v|}+2^a C(v),
--    \qquad C(v)\ge FD
--   $$
--   where the last bound holds for every rotation $v$ of $w$.
--   Prove **$D\nmid C(w)$** under the following additional hypotheses.
--
--   ### Period, clock and returns
--
--   Take the conditions of the [modular return problem](https://prove2.me/theorems/0714131a-6f2d-5e4b-b7c4-9b8d7068aee9).
--   For some positive integers $a,b$,
--   $$
--    p=111202a+79335b,\qquad H=176251a+125743b,\qquad
--    h\ge44,\quad p3^h<5^h,\quad F\Lambda<h,\quad\Lambda<2/3.
--   $$
--   The number $d(v)$ of positions at which a rotation $v$ differs
--   from the word with letters $\lfloor(i+1)H/p\rfloor-\lfloor iH/p\rfloor$
--   satisfies $25d(v)^2>36p$ for every rotation.
--
--   Write $\ell=\lfloor\log_2 p\rfloor$, $c=117/200$,
--   $G_0=0$, $G_{n+1}=1+(1+c)G_n$ and
--   $$
--    M=\begin{cases}
--    \ell+25 & p<2^{23},\\
--    \ell+43 & 2^{23}\le p<2^{39},\\
--    177+76\ell & p\ge2^{39}.
--    \end{cases}
--   $$
--   For each proper shift $0<t<p$ write $d_t=\#\{i<p:e_i\ne e_{i+t}\}$,
--   $E_t=\sum_{i<p}\max(0,e_{i+t}-e_i)$ and
--   $\rho(j)=\min((jt)\bmod p,p-((jt)\bmod p))$. Assume
--   $$
--    p\le G_{d_t}(M+\min(c\rho(1),E_t)),\qquad
--    d_t\ge4,\quad E_t\ge9,\quad \rho(1)\le48\ \Longrightarrow\ d_t\ge17 .
--   $$
--   Whenever $k>0$, $b=\rho(k)>0$, $0\le N\le p$ and $N\le\rho(j)$ for
--   all $0<j<k$, require $N+1\le G_{d_t+1}(M+\min(cb,E_b))$.
--
--   ### Three further restrictions
--
--   1. For $0<t<p$ with $2t\ne p$ and $d_t\le4$, require
--      $2911\gcd(t,p)<63400M$.
--   2. For a cut $a$ let $S_j=\sum_{i<j}e_{a+i}$. Call the cut centered if
--      $pS_j\le jH$ for $0\le j\le p$. Assume there is one centered cut
--      $0\le a<p$ with all five [column bounds](https://prove2.me/theorems/6cc52485-1282-5994-945c-286715b745a7)
--      at charge $B=M$, simultaneously for every proper positive divisor $g$ of $p$.
--      More explicitly, a column $i<g$ has representatives $u=i+kg<p$.
--      Let $J$ be the columns where the letters $e_{a+u}$ vary, and $r=|J|$.
--      Require $r>0$ and $2r\le d_t$ for every shift with gcd $g$.
--      For integers $200\le m\le316$ and $L\ge0$, if every $i\in J$ has
--      two distinct representatives satisfying $317kg+mi\le200S_u+L$,
--      require $(317-m)gm^r\le(317^r-m^r)(200M+L+m-200)$.
--      For $r\le12$, if $300j\le200S_j+W$ at both $j=i,i+g$ for
--      every $i\in J$, require $g<200M+W+100$.
--      If $g-v$ consecutive cyclic columns avoid $J$, $0\le v\le g$,
--      require $83g+317\le200M+317v$. If $n\le g$ columns immediately
--      preceding $i$ avoid $J$ and two distinct representatives $u$ of $i$
--      satisfy $uH\le p(S_u+Z)$, require $2\cdot3^n\le2^{M+Z}$.
--      Both $W$ and $Z$ range over the nonnegative integers.
--   3. Assume there is a centered cut $a$ for the [window tests](https://prove2.me/theorems/c0a1f9e4-e43f-5700-be1f-0a82dce5ea51).
--      It may differ from the column cut. For $0\le L\le p$ let $P_L$ be
--      the number of distinct length-$L$ cyclic factors. Require
--      $$
--       \#\{r<p:2^M3^r<2^{S_r+1}3^L\}\le P_L .
--      $$
--      Also take arbitrary integers $0\le F'\le F$, $q\ge0$.
--      Count starts $b<p$ for which some $0\le j\le L$ satisfies
--      $$
--       2^M3^r<2^{S_r}(F'+q\,2^{U+1}3^j),\qquad
--       r=(b+j-a)\bmod p,\quad U=\sum_{j\le i<L}e_{b+i}.
--      $$
--      Require this count to be at most $qP_L$ for every $L,F',q$ at the same cut.
-- source:
--   Original reduction of https://prove2.me/theorems/0714131a-6f2d-5e4b-b7c4-9b8d7068aee9 by the finite rotation, exceptional-column and low-window results https://prove2.me/theorems/54d746fc-1035-5f29-acf1-ca5d3e59a615, https://prove2.me/theorems/6cc52485-1282-5994-945c-286715b745a7 and https://prove2.me/theorems/c0a1f9e4-e43f-5700-be1f-0a82dce5ea51. Statement syracuse_primitive_word_residual_after_columns_and_windows (capacity/assemble_panels.py, lines 17–34, and PanelDomain/Tests.lean, revision 9d0bc9b5e49c5624b2f6a7f9a44e4f729ab2e36a).

import Mathlib
import Definitions.hex_86.hex_45.Def_syracuseOffsetMod

set_option autoImplicit false

theorem syracuse_primitive_word_residual_after_columns_and_windows (w : List ℕ)
    (hpositive : ∀ a ∈ w, 0 < a)
    (hprimitive : ∀ d : ℕ, 0 < d → d < w.length → w.rotate d ≠ w)
    (hgap : 3 ^ w.length < 2 ^ w.sum)
    (hrotated : ∀ i : ℕ, i < w.length →
      6148849664 * (2 ^ w.sum - 3 ^ w.length) ≤ syracuseAffineConstant (w.rotate i))
    (hcoords : ∃ a b : ℕ, 0 < a ∧ 0 < b ∧
      w.length = 111202*a + 79335*b ∧ w.sum = 176251*a + 125743*b)
    (hruns : 44 ≤ (w.filter (fun a => 2 ≤ a)).length)
    (hperiod : w.length * 3^(w.filter (fun a => 2 ≤ a)).length <
      5^(w.filter (fun a => 2 ≤ a)).length)
    (hcharge : (6148849664 : ℝ) * ((w.sum : ℝ) * Real.log 2 - (w.length : ℝ) * Real.log 3) <
      (w.filter (fun a => 2 ≤ a)).length)
    (hstrip : (w.sum : ℝ) * Real.log 2 - (w.length : ℝ) * Real.log 3 < 2/3)
    (hedits : ∀ d : ℕ, 36 * w.length < 25 *
      ((Finset.range w.length).filter (fun i =>
        (w.rotate d).getD i 0 ≠ (i+1)*w.sum/w.length - i*w.sum/w.length)).card ^ 2)
    (hreturns : ∀ t : ℕ, 0 < t → t < w.length →
      let p := w.length
      let q := Nat.log 2 p
      let B := (if p < 2^23 then q+25 else if p < 2^39 then q+43 else 177+76*q)
      let d := ((Finset.range p).filter (fun i =>
        w.getD (i % p) 0 ≠ w.getD ((i+t) % p) 0)).card
      let E := ∑ i ∈ Finset.range p, (w.getD ((i+t) % p) 0 - w.getD (i % p) 0)
      let r := min t (p-t)
      117*p*200^d ≤ (317^d-200^d)*(200*B + min (117*r) (200*E)) ∧
      (4 ≤ d ∧ 9 ≤ E ∧ (r ≤ 48 → 17 ≤ d)) ∧
      (∀ k N : ℕ, 0 < k → N ≤ p →
        let ρ := fun j : ℕ => min ((j*t)%p) (p-(j*t)%p)
        let b := ρ k
        let E' := ∑ i ∈ Finset.range p, (w.getD ((i+b) % p) 0 - w.getD (i % p) 0)
        0 < b → (∀ j : ℕ, 0 < j → j < k → N ≤ ρ j) →
          117*(N+1)*200^(d+1) ≤ (317^(d+1)-200^(d+1))*(200*B + min (117*b) (200*E'))))
    (hfour : ∀ t : ℕ, 0 < t → t < w.length → 2*t ≠ w.length →
      let p := w.length
      let q := Nat.log 2 p
      let B := (if p < 2^23 then q+25 else if p < 2^39 then q+43 else 177+76*q)
      let d := ((Finset.range p).filter (fun i =>
        w.getD (i % p) 0 ≠ w.getD ((i+t) % p) 0)).card
      d ≤ 4 → 2911*Nat.gcd t p < 63400*B)
    (hcolumns : let p := w.length
    let H := w.sum
    let q := Nat.log 2 p
    let B := (if p < 2^23 then q+25 else if p < 2^39 then q+43 else 177+76*q)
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
          2 * 3^n ≤ 2^(B+Z)))
    (hwindows : let p := w.length
    let H := w.sum
    let I := Finset.range p
    let count := fun V : ℕ → Prop => (@Finset.filter ℕ V (fun i => Classical.propDecidable (V i)) I).card
    let A := fun L b : ℕ => (w.rotate b).take L
    let P := fun L : ℕ => (I.image (A L)).card
    let E := fun b j : ℕ => ∑ i ∈ Finset.range j, w.getD ((b+i)%p) 0
    let Z := fun L b j : ℕ => 2^(E b L - E b j + 1) * 3^j
    let l := Nat.log 2 p
    let B := (if p < 2^23 then l+25 else if p < 2^39 then l+43 else 177+76*l)
    ∃ a < p,
      let S := fun r : ℕ => ((w.rotate a).take r).sum
      (∀ r ≤ p, p*S r ≤ r*H) ∧
      ∀ L ≤ p,
        (∀ F q : ℕ, F ≤ 6148849664 →
          count (fun b => ∃ j ∈ Finset.range (L+1),
            let r := (b+j+p-a)%p
            2^B * 3^r < 2^S r * (F + q * Z L b j)) ≤ q * P L) ∧
        (I.filter (fun r => 2^B * 3^r < 2^(S r+1) * 3^L)).card ≤ P L) :
    ¬(2 ^ w.sum - 3 ^ w.length) ∣ syracuseAffineConstant w := by sorry
