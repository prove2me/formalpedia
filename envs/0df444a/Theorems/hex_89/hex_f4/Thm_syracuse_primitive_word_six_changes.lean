-- Prove2me | Theorems.hex_89.hex_f4.Thm_syracuse_primitive_word_six_changes
-- name    : syracuse_primitive_word_six_changes
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-12T03:21:41.586255+00:00
-- url     : https://prove2.me/theorems/89f48ae3-8216-5655-9b63-229275f66519
-- title:
--   At least six changes at every proper rotation of a sufficiently long primitive integral Syracuse word
-- statement:
--   Let $w$ be a word of $p$ positive integers, with sum $H$. Assume
--   that no rotation by $0<t<p$ fixes the word and $D=2^H-3^p>0$.
--   Define
--   $$
--    C(\varnothing)=0,\qquad C(a\,v)=3^{|v|}+2^a C(v),\qquad
--    K=D/\gcd(D,C(w)).
--   $$
--   Write $d_t$ for the number of indices $0\le i<p$ with
--   $w_i\ne w_{(i+t)\bmod p}$.
--
--   There exist positive integers $m,p_0$, independent of $w$ and $t$,
--   such that for every $p\ge p_0$ and every proper rotation $0<t<p$,
--   $$
--    d_t\le 5\ \Longrightarrow\ 2^p<K^m,\qquad
--    D\mid C(w)\ \Longrightarrow\ d_t\ge 6 .
--   $$
--   This includes a rotation by half a lap when $p$ is even. It gives
--   no numerical value for $p_0$.
-- source:
--   Original theorem on five changed letters, syracuse_primitive_word_six_changes (Sparse/Power.lean, lines 32–68, revision 2c30133def942997716eb5488a1515d884892baa). The reduction uses the open p-adic subspace theorem https://prove2.me/theorems/fce873f8-d594-4fb4-8f8a-e6c58c6ee72d (see Bilu, Theorem 2.3, https://www.numdam.org/item/AST_2008__317__1_0.pdf#page=7). It extends the non-half rotation result https://prove2.me/theorems/54d746fc-1035-5f29-acf1-ca5d3e59a615. The motivating nondivisibility question is https://prove2.me/theorems/0714131a-6f2d-5e4b-b7c4-9b8d7068aee9.

import Mathlib
import Definitions.hex_86.hex_45.Def_syracuseOffsetMod

set_option autoImplicit false

theorem syracuse_primitive_word_six_changes :
    ∃ m p₀ : ℕ, 0 < m ∧ 0 < p₀ ∧ ∀ w : List ℕ,
      (∀ a ∈ w, 0 < a) →
      (∀ t : ℕ, 0 < t → t < w.length → w.rotate t ≠ w) →
      3 ^ w.length < 2 ^ w.sum →
      p₀ ≤ w.length →
      ∀ t : ℕ, 0 < t → t < w.length →
        let p := w.length
        let D := 2 ^ w.sum - 3 ^ p
        let K := D / Nat.gcd D (syracuseAffineConstant w)
        let d := ((Finset.range p).filter (fun i =>
          w.getD (i % p) 0 ≠ w.getD ((i+t) % p) 0)).card
        (d ≤ 5 → 2^p < K^m) ∧ (D ∣ syracuseAffineConstant w → 6 ≤ d) := by sorry
