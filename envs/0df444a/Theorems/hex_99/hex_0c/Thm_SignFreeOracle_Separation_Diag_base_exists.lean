-- Prove2me | Theorems.hex_99.hex_0c.Thm_SignFreeOracle_Separation_Diag_base_exists
-- name    : SignFreeOracle.Separation.Diag.base_exists
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T01:58:22.321025+00:00
-- url     : https://prove2.me/theorems/990c3666-9b00-4722-9945-1dfea2a28c27
-- title:
--   Existence of high-girth regular base graphs
-- statement:
--   For every sufficiently large admissible $n$ there is a graph satisfying the base-graph conditions of Lemma 3.5: a connected simple $n$-regular graph $B$ on $N_B$ vertices with
--   $$2^{n^3\log_2^2 n}\le N_B\le 2^{2n^3\log_2^2 n},\qquad \mathrm{girth}(B)\ge 100\,n^{5/2}\log_2 n.$$
--
--   This is the existential part of Lemma 3.5. It follows from the Erdős–Sachs theorem (an edge-maximal graph of maximum degree $n$ and girth at least $g$ on an even number $N\gg n^{2g}$ of vertices is $n$-regular) and a component-merging step: replacing a non-bridge edge $a_1b_1$ of one component and an edge $a_2b_2$ of another by $a_1a_2,b_1b_2$ preserves regularity and girth and reduces the number of components.
-- source:
--   Hamoudi-Le Borgne-Teganahally Sridhara, Quantum Advantage with Sign-Free Proofs (arXiv 2601), Sec. 3.2, base graph of Definition 3.6 (Erdos-Sachs high-girth regular graphs)

import Definitions.hex_f2.hex_29.Def_SignFreeOracle_Separation_Family

set_option autoImplicit false

namespace SignFreeOracle.Separation.Diag

open SignFreeOracle.Separation

theorem base_exists : ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → Admissible n →
    ∃ (NB : ℕ) (B : SimpleGraph (Fin NB)), BaseConditions n NB B := by sorry

end SignFreeOracle.Separation.Diag
