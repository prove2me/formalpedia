-- Prove2me | Theorems.hex_7c.hex_38.Thm_New_Strip_zeroFree_five_sixths
-- name    : New.Strip.zeroFree_five_sixths
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-05T18:03:00.797486+00:00
-- url     : https://prove2.me/theorems/7c38839e-b4fa-532b-83d6-58badeb7324c
-- title:
--   $\zeta$ has no zeros with $\operatorname{Re}s>5/6$
-- statement:
--   For every complex $s$ with $$\operatorname{Re} s>\tfrac56,$$ we have $\zeta(s)\neq 0$.
--
--   In englishar's layered edition of Alpöge's Lean proof this half-plane is proved from the base layer `Strip` alone, without the proof's Galois input, with chain length $m\approx x^{1/6}$.
-- source:
--   englishar/riemann-hypothesis-layered, src/Strip/New/Strip/FiveSixths.lean (Apache-2.0), https://github.com/englishar/riemann-hypothesis-layered ; Galois-free strip from the machinery of Alpöge's proof (readable edition, Anthropic PBC, Apache-2.0)

import Mathlib

namespace New.Strip
theorem zeroFree_five_sixths (s : ℂ) (hs : 5 / 6 < s.re) : riemannZeta s ≠ 0 := by
  sorry
end New.Strip
