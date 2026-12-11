-- Prove2me | Theorems.hex_87.hex_38.Thm_New_Strip_zeroFree_four_fifths
-- name    : New.Strip.zeroFree_four_fifths
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-05T18:02:59.857357+00:00
-- url     : https://prove2.me/theorems/873846f5-e027-59e7-ad4c-fa0e9cb9d42b
-- title:
--   $\zeta$ has no zeros with $\operatorname{Re}s>4/5$
-- statement:
--   For every complex $s$ with $$\operatorname{Re} s>\tfrac45,$$ we have $\zeta(s)\neq 0$.
--
--   This zero-free half-plane is weaker than the Riemann hypothesis. In englishar's layered edition of Alpöge's Lean proof it is proved from the base layer `Strip` alone, without the proof's input from $\ell$-adic Galois representations, by running the method with chain length $m\approx x^{1/5}$ instead of $x^{1/2}$.
-- source:
--   englishar/riemann-hypothesis-layered, src/Strip/New/Strip/FourFifths.lean (Apache-2.0), https://github.com/englishar/riemann-hypothesis-layered ; Galois-free strip from the machinery of Alpöge's proof (readable edition, Anthropic PBC, Apache-2.0)

import Mathlib

namespace New.Strip
theorem zeroFree_four_fifths (s : ℂ) (hs : 4 / 5 < s.re) : riemannZeta s ≠ 0 := by
  sorry
end New.Strip
