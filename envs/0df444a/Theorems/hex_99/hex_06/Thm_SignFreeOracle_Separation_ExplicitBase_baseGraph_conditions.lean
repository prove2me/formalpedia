-- Prove2me | Theorems.hex_99.hex_06.Thm_SignFreeOracle_Separation_ExplicitBase_baseGraph_conditions
-- name    : SignFreeOracle.Separation.ExplicitBase.baseGraph_conditions
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:18:57.236037+00:00
-- url     : https://prove2.me/theorems/99069ab0-70c9-44c0-99b7-e8c023243234
-- title:
--   The searched base graph satisfies the base conditions
-- statement:
--   **The exhaustive search finds a valid base graph.**
--
--   There is an $n_0$ such that for every $n\ge n_0$ the graph $B=\mathrm{baseGraph}(n)$ produced by the exhaustive search satisfies the base conditions of Definition 3.6. That is, $B$ is connected and $n$-regular, its vertex count $N=2^{n^3L_0(n)^2}$ satisfies
--
--   $$
--   2^{\,n^3\log_2^2 n}\;\le\; N\;\le\; 2^{\,2n^3\log_2^2 n},
--   $$
--
--   and every cycle of $B$ has length at least $100\,n^2\sqrt n\,\log_2 n$.
--
--   The search finds a graph because, by the Erdős–Sachs theorem, a connected $n$-regular graph of girth at least $g(n)=100n^2(\lfloor\sqrt n\rfloor+1)L_0(n)$ exists on $N$ vertices once $N>(n+1)^{2g(n)}$, which holds for all large $n$. The test applied by the search is sound and complete for these three properties.
-- source:
--   Hamoudi-Le Borgne-Teganahally Sridhara, Quantum Advantage with Sign-Free Proofs, Sec. 3.2, Lemma 3.5 and Definition 3.6 (base conditions); Erdos-Sachs theorem

import Definitions.hex_db.hex_44.Def_SignFreeOracle_Separation_ExplicitBase
import Definitions.hex_f2.hex_29.Def_SignFreeOracle_Separation_Family

set_option autoImplicit false

namespace SignFreeOracle.Separation.ExplicitBase

theorem baseGraph_conditions :
    ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → BaseConditions n (baseN n) (baseGraph n) := by sorry

end SignFreeOracle.Separation.ExplicitBase
