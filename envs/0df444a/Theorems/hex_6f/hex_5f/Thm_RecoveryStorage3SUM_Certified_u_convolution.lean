-- Prove2me | Theorems.hex_6f.hex_5f.Thm_RecoveryStorage3SUM_Certified_u_convolution
-- name    : RecoveryStorage3SUM.Certified.u_convolution
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T12:17:16.859961+00:00
-- url     : https://prove2.me/theorems/6f5f9ebe-7012-5b42-9779-0b538d05fd32
-- title:
--   Power sums of a residue class as cyclic convolutions
-- statement:
--   Section 5.3, computing the check.
--
--   Let $p>0$ and $r<p$. Write $S_e[u]$ and $T_e[u]$ for the sums of $a^e$ over $a\in A$, and of $b^e$ over $b\in B$, with residue $u$, and let $v=(r-u)\bmod p$. Then
--   $$U_0(r)=\sum_{u<p}S_0[u]T_0[v],\qquad U_1(r)=\sum_{u<p}\bigl(S_1[u]T_0[v]+S_0[u]T_1[v]\bigr),$$
--   $$U_2(r)=\sum_{u<p}\bigl(S_2[u]T_0[v]+2S_1[u]T_1[v]+S_0[u]T_2[v]\bigr).$$
--
--   Each sum is a cyclic convolution of residue power sums, so all of $U_0,U_1,U_2$ are computed for every $r<p$ by fast Fourier transforms in $O(p\log p)$ time.
--
--   **Formalization Note** The residue $(r-u)\bmod p$ is written $(r+p-u)\bmod p$ in natural-number arithmetic.
-- source:
--   Carmel, Kosoburd, Krauthgamer, Recovery Beats Storage: Improved Space for Preprocessed 3SUM, STOC 2027 submission #561, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/561.pdf, §5.3 (Certified answers), pp.14-16

import Mathlib
import Definitions.hex_ab.hex_3c.Def_RecoveryStorage3SUM_Certified

set_option autoImplicit false

namespace RecoveryStorage3SUM.Certified

open RecoveryStorage3SUM.Adaptive

/-- Section 5.3, p.15: the power sums `U_e(r)` of the class of `r` are cyclic convolutions of the
residue power sums `S_e = pw A` and `T_e = pw B`, with `v = (r - u) mod p`. -/
theorem u_convolution (A B : Finset ℤ) (p r : ℕ) (hp : 0 < p) (hr : r < p) :
    U A B p 0 r = ∑ u ∈ Finset.range p, pw A p 0 u * pw B p 0 ((r + p - u) % p) ∧
      U A B p 1 r = ∑ u ∈ Finset.range p,
        (pw A p 1 u * pw B p 0 ((r + p - u) % p) + pw A p 0 u * pw B p 1 ((r + p - u) % p)) ∧
      U A B p 2 r = ∑ u ∈ Finset.range p,
        (pw A p 2 u * pw B p 0 ((r + p - u) % p) + 2 * (pw A p 1 u * pw B p 1 ((r + p - u) % p)) +
          pw A p 0 u * pw B p 2 ((r + p - u) % p)) := by sorry

end RecoveryStorage3SUM.Certified
