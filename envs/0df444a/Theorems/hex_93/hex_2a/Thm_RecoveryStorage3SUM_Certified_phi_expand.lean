-- Prove2me | Theorems.hex_93.hex_2a.Thm_RecoveryStorage3SUM_Certified_phi_expand
-- name    : RecoveryStorage3SUM.Certified.phi_expand
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T12:17:16.612667+00:00
-- url     : https://prove2.me/theorems/932ad2bf-8974-5ce9-ab1c-b7582061c55e
-- title:
--   Expansion of the check sum $\Phi(c)$
-- statement:
--   Section 5.3, computing the check.
--
--   For integer sets $A,B$, a modulus $p$ and a target $c$ with $r=c\bmod p$,
--   $$\Phi(c)=U_2(r)-2c\,U_1(r)+c^2\,U_0(r),$$
--   where $U_e(r)$ is the sum of $(a+b)^e$ over the class of $r$.
--
--   The arrays $U_0,U_1,U_2$ do not depend on the target, so the query procedure computes them once per run and evaluates $\Phi(c)$ for each target in constant time.
-- source:
--   Carmel, Kosoburd, Krauthgamer, Recovery Beats Storage: Improved Space for Preprocessed 3SUM, STOC 2027 submission #561, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/561.pdf, §5.3 (Certified answers), pp.14-16

import Mathlib
import Definitions.hex_ab.hex_3c.Def_RecoveryStorage3SUM_Certified

set_option autoImplicit false

namespace RecoveryStorage3SUM.Certified

open RecoveryStorage3SUM.Adaptive

/-- Section 5.3, p.15: `Φ(c) = U₂(r) - 2c U₁(r) + c² U₀(r)` for `r = c mod p`. -/
theorem phi_expand (A B : Finset ℤ) (p : ℕ) (c : ℤ) :
    phi A B p c = U A B p 2 (residue p c) - 2 * c * U A B p 1 (residue p c) +
      c ^ 2 * U A B p 0 (residue p c) := by sorry

end RecoveryStorage3SUM.Certified
