-- Prove2me | Theorems.hex_49.hex_e3.Thm_RobustQAC0_corollary_13
-- name    : RobustQAC0.corollary_13
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:24:44.299406+00:00
-- url     : https://prove2.me/theorems/49e3237d-0af4-554b-a7d2-e039cc66b0f4
-- title:
--   Corollary 13 — $\mathrm{TC0}\subseteq\mathrm{EQAC0}\circ\mathrm{NC0}$
-- statement:
--   Every language in TC0 (exactly decided by constant-depth polynomial-size Boolean circuits over $\{\neg\}\cup\{\mathrm{THR}_{\ge k}:k\ge0\}$ with unbounded fan-in) is in $\mathrm{EQAC0}\circ\mathrm{NC0}$: it equals $g\circ h$ for an NC0 map $h$ of polynomial output length and a language $g\in\mathrm{EQAC0}$.
--
--   Differences from the source:
--   - reading: TC0, NC0 maps and $g$ "computable in EQAC0" (described informally, p. 6-7, with reference to [AB09, J+12]) → the standard non-uniform definitions of `RobustQAC0.BoolCircuit`; $g$ a language in EQAC0 applied at length $q(N)$; reason: the paper gives no formal definition; these are the textbook ones, and requiring $g$ to be a single EQAC0 language is the stricter reading
-- source:
--   Grier, Morris, Wu, The Robustness of QAC0, arXiv:2610.02154v1, Corollary 13, p. 19

import Mathlib
import Definitions.hex_26.hex_c1.Def_RobustQAC0_BoolCircuit
import Definitions.hex_82.hex_45.Def_RobustQAC0_Classes

namespace RobustQAC0

/-- **Corollary 13**, arXiv:2610.02154v1, p. 19: `TC0 ⊆ EQAC0 ∘ NC0`. Every language decided by
constant-depth polynomial-size threshold circuits (`{¬} ∪ {THR_{≥k}}`, unbounded fan-in) is of
the form `g ∘ h` with `h` an NC0 map of polynomial output length and `g ∈ EQAC0`. -/
theorem corollary_13 : ∀ L : Language, InTC0 L → InEQAC0CompNC0 L := by sorry

end RobustQAC0
