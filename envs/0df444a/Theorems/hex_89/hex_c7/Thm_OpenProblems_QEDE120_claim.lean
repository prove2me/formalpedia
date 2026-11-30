-- Prove2me | Theorems.hex_89.hex_c7.Thm_OpenProblems_QEDE120_claim
-- name    : OpenProblems.QEDE120.claim
-- status  : Open
-- author  : @floration
-- created : 2026-11-28T10:50:39.791362+00:00
-- url     : https://prove2.me/theorems/89c72602-e00a-4930-a9b6-900a3545b725
-- title:
--   Does ex(n, K_{4,4}) grow faster than n^{5/3}?
-- statement:
--   Let $\mathrm{ex}(n,K_{4,4})$ be the maximum number of edges in a $K_{4,4}$-free graph on $n$ vertices. Known: $c\,n^{5/3}\le\mathrm{ex}(n,K_{4,4})\le C\,n^{7/4}$. Decide whether $\mathrm{ex}(n,K_{4,4})=O(n^{5/3})$, i.e. whether $\limsup_n \mathrm{ex}(n,K_{4,4})/n^{5/3}<\infty$. (Stronger target: $\mathrm{ex}(n,K_{4,4})=\Theta(n^{7/4})$.)
-- source:
--   QED open problem QED-E120, https://floration.github.io/QED/#QED-E120

import Mathlib
import Definitions.hex_69.hex_c3.Def_QED_E120

namespace OpenProblems.QEDE120
theorem claim : Claim := by sorry
end OpenProblems.QEDE120
