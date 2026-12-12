-- Prove2me | Theorems.hex_54.hex_d7.Thm_syracuse_primitive_word_four_change_rotation
-- name    : syracuse_primitive_word_four_change_rotation
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-12T03:08:00.73568+00:00
-- url     : https://prove2.me/theorems/54d746fc-1035-5f29-acf1-ca5d3e59a615
-- title:
--   Exponential denominators for non-half rotations with at most four Syracuse letter changes
-- statement:
--   Let $w$ be a word of positive integers, of length $p$ and sum $H$.
--   Assume that no rotation by $t$ with $0<t<p$ fixes $w$, and put
--   $$
--    D=2^H-3^p>0,\qquad C(\varnothing)=0,\qquad
--    C(a\,v)=3^{|v|}+2^a C(v),\qquad K=D/\gcd(D,C(w)).
--   $$
--   Write $q=\lfloor\log_2 p\rfloor$ and define
--   $$
--    B=\lceil\log_2 K\rceil+
--    \begin{cases}
--    q+25 & p<2^{23},\\
--    q+43 & 2^{23}\le p<2^{39},\\
--    177+76q & p\ge2^{39}.
--    \end{cases}
--   $$
--
--   There exist positive integers $m,p_0$, independent of the word and
--   the shift, with the following property. Take any $0<t<p$ with
--   $2t\ne p$. Suppose at most four indices $0\le i<p$ satisfy
--   $w_i\ne w_{(i+t)\bmod p}$. Then
--   $$
--    2911\gcd(t,p)<63400 B,\qquad
--    p\ge p_0\ \Longrightarrow\ 2^p<K^m.
--   $$
--   In particular $D\mid C(w)$ implies $p<p_0$. The first bound applies
--   at every period. The proof gives no numerical value for $p_0$.
-- source:
--   Original theorem on the four-change case, syracuse_primitive_word_four_change_rotation (Rotation/Denominator.lean, lines 42–84, revision 5afa19e4ee8df85ec4d6656d26c7b610a8c24a4a). The motivating word exclusion is https://prove2.me/theorems/0714131a-6f2d-5e4b-b7c4-9b8d7068aee9. This strengthens the rotation bounds at https://prove2.me/theorems/29f98248-5bcb-57f4-bd77-632ebd0d8f88 using continued fractions and common cyclic columns. The two-logarithm estimate is https://prove2.me/theorems/4e77ff11-7a8f-5bb4-bcab-91d9a1e8d7a4.

import Mathlib
import Definitions.hex_86.hex_45.Def_syracuseOffsetMod

set_option autoImplicit false

theorem syracuse_primitive_word_four_change_rotation :
    ∃ m p₀ : ℕ, 0 < m ∧ 0 < p₀ ∧ ∀ w : List ℕ,
      (∀ a ∈ w, 0 < a) →
      (∀ t : ℕ, 0 < t → t < w.length → w.rotate t ≠ w) →
      3 ^ w.length < 2 ^ w.sum →
      ∀ t : ℕ, 0 < t → t < w.length → 2*t ≠ w.length →
        let p := w.length
        let D := 2 ^ w.sum - 3 ^ p
        let K := D / Nat.gcd D (syracuseAffineConstant w)
        let q := Nat.log 2 p
        let B := Nat.clog 2 K + (if p < 2^23 then q+25 else if p < 2^39 then q+43 else 177+76*q)
        let d := ((Finset.range p).filter (fun i =>
          w.getD (i % p) 0 ≠ w.getD ((i+t) % p) 0)).card
        d ≤ 4 → 2911*Nat.gcd t p < 63400*B ∧
          (p₀ ≤ p → 2^p < K^m) ∧
          (D ∣ syracuseAffineConstant w → p < p₀) := by sorry
