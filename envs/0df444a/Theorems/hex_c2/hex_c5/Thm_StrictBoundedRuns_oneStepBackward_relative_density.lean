-- Prove2me | Theorems.hex_c2.hex_c5.Thm_StrictBoundedRuns_oneStepBackward_relative_density
-- name    : StrictBoundedRuns.oneStepBackward_relative_density
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-03T18:31:14.998678+00:00
-- url     : https://prove2.me/theorems/c2c528ff-6980-504c-9e5f-aec01977aad2
-- title:
--   Strict one-step predecessors have relative density $28/59049$ among native residues
-- statement:
--   Use the guarded maps $A,B$ (guards $v_2(81x+7)=11$ and $16$; $\mathrm{step}(a,x)=(3^{t_a}x+c_a)/2^{b_a}$ with $(b,t,c)=(11,7,189)$ for $A$ and $(16,10,5103)$ for $B$), native starts $x\equiv 9 \pmod{10}$, the composite map $\mathrm{walk}(w,\cdot)$ of a word $w$ over $\{A,B\}$, the predicate "$w$ is successful from $x$" ($x$ native and every guard along $w$ holds), the word clock $\mathrm{clock}(w)=\sum b_a$, and from `collatzStrictBoundedRunsCycle` the ternary exponent $P(w)=\sum t_a$ and the ordered numerator $N_w$ ($N_{[\,]}=0$, $N_{a::w}=3^{P(w)}c_a+2^{b_a}N_w$); the objects of `collatzStrictBoundedRunsBackward` are described in that bundle.
--
--   **Theorem.** In one period $0\le y<10\cdot 3^{10}$, the set `oneStepBackwardWindow` of residues in the classes $729$ and $11799+21870\,i$ ($0\le i<27$) and the set of native residues $9+10\,i$ ($0\le i<59049$) satisfy
--
--   $$59049\cdot|\text{window}| \;=\; 28\cdot|\text{native residues}|,$$
--
--   that is, the window has $28$ elements and the native section $59049$. By the companion theorem `StrictBoundedRuns.hasStrictPredecessor_iff_periodResidue`, the window is exactly the set of $y<10\cdot 3^{10}$ that have a strict one-step predecessor, so these predecessors have relative density $28/59049$ inside the native section.
-- source:
--   collatz-frontier (private repo), research/lean-htheta/BoundedRunR9.lean, sha256 816e36bf0301f00454bafd3f4530e8a7e3e91d29464570ed1b2cc77f10067017 (namespace StrictBoundedRuns). Original formalization of this contribution; no external source. Theorem oneStepBackward_relative_density.

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_c9.hex_6b.Def_collatzStrictBoundedRunsBackward

namespace StrictBoundedRuns

theorem oneStepBackward_relative_density :
    oneStepBackwardWindow.card * 59049 =
      28 * backwardNativeResidues.card := by sorry

end StrictBoundedRuns
