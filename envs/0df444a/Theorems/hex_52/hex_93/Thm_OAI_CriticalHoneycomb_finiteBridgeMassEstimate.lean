-- Prove2me | Theorems.hex_52.hex_93.Thm_OAI_CriticalHoneycomb_finiteBridgeMassEstimate
-- name    : OAI.CriticalHoneycomb.finiteBridgeMassEstimate
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-30T13:49:46.806173+00:00
-- url     : https://prove2.me/theorems/52939ad3-f763-5b98-8854-9d19f0c9fe99
-- title:
--   Proposition 2.1(1) — the critical strict-bridge mass of a honeycomb strip of height h satisfies B_h ≍ (1+h)^{-1/4}
-- statement:
--   There are real numbers $c>0$ and $C>0$ such that for every natural number $h$
--   $$c\,(1+h)^{-1/4}\;\le\;B_h\;\le\;C\,(1+h)^{-1/4},$$
--   compared in $[0,\infty]$; in particular every $B_h$ is finite. Here (bundle `Def_HoneycombBridgeMassSupport`) $B_0=1$ and, for $h\ge1$, $B_h$ is the sum of $\kappa^{m}$, $\kappa=(2+\sqrt2)^{-1/2}$, over all self-avoiding paths of $m$ adjacent triangles of the unit triangular tiling (vertices of the dual honeycomb lattice) that stay in the rows $0\le j<h$, start at the up triangle $\mathrm{up}(0,0)$ on a fixed bottom port, and end at any down triangle $\mathrm{down}(i,h-1)$ of the top row, so on any top port.
--
--   This is the first sentence of Proposition 2.1, item 1, of the preprint below (p. 4): "For every integer $h \ge 0$, $B_h \asymp (1+h)^{-1/4}$", where "Write $B_h$ for its critical bridge mass from one fixed bottom port, summed over all compatible top ports, and put $B_0 = 1$." The preprint records the proposition as a finite input proved in a companion paper. The same estimate is the last clause of Theorem 1.1 of OpenAI's preprint "Critical strip-crossing mass on the honeycomb lattice", "$\mathcal B_N \asymp N^{-1/4}$", which that paper restates as "$\mathcal B_N \asymp (1+N)^{-1/4}$ for $N\ge0$" with the convention $\mathcal B_0=1$ (p. 2).
--
--   Source: OpenAI's openai/math, result family 237 ("The three-quarter exponent for honeycomb self-avoiding walk"), comparator challenge `lean/ComparatorChallenges/HoneycombBridgeMassSupport.lean` at commit 3344da5, published here verbatim apart from the challenge's docstring, whose content is this description. Preprint: OpenAI, [Critical honeycomb chords with prescribed boundary endpoints](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Critical-honeycomb-chords-with-prescribed-boundary-endpoints-September-26-2026/main.pdf) (September 26, 2026); OpenAI's family page assigns the challenge to this preprint.
-- source:
--   OpenAI, "Critical honeycomb chords with prescribed boundary endpoints" (preprint, September 26, 2026), Proposition 2.1, item 1, p. 4, https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Critical-honeycomb-chords-with-prescribed-boundary-endpoints-September-26-2026/main.pdf; OpenAI Math Release, result family 237; comparator challenge https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/HoneycombBridgeMassSupport.lean, Apache License 2.0

import Definitions.hex_d8.hex_dc.Def_HoneycombBridgeMassSupport

namespace OAI

namespace CriticalHoneycomb
open scoped ENNReal

theorem finiteBridgeMassEstimate : FiniteBridgeMassEstimate := by
  sorry

end CriticalHoneycomb

end OAI
