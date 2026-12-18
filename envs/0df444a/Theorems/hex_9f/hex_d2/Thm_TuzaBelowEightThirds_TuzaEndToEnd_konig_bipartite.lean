-- Prove2me | Theorems.hex_9f.hex_d2.Thm_TuzaBelowEightThirds_TuzaEndToEnd_konig_bipartite
-- name    : TuzaBelowEightThirds.TuzaEndToEnd.konig_bipartite
-- status  : Proved
-- author  : @geoboy
-- created : 2026-12-17T20:54:37.845273+00:00
-- url     : https://prove2.me/theorems/9fd2ab60-3c82-57f3-ab9e-3cf3260c4f2c
-- title:
--   König's Min-Max Theorem for Finite Bipartite Relations
-- statement:
--   Let $\alpha$ and $\beta$ be finite types with decidable equality, let $R : \alpha \to \beta \to \mathrm{Prop}$ be a decidable bipartite relation, and let $M \subseteq \alpha \times \beta$ be a maximum-cardinality bipartite matching (`IsBipMatching R M` satisfying $|M'| \le |M|$ for every matching $M'$). Then there exist left and right vertex subsets $C_L \subseteq \alpha$ and $C_R \subseteq \beta$ forming a bipartite vertex cover (`IsBipCover R CL CR`, i.e., $R(a, b) \implies a \in C_L \vee b \in C_R$) whose combined size equals the matching size:
--
--   $$\exists C_L \subseteq \alpha,\ C_R \subseteq \beta,\qquad \mathrm{IsBipCover}(R, C_L, C_R) \ \wedge\ |C_L| + |C_R| = |M|.$$
--
--   This self-contained formalization of König's duality theorem powers the boundary-group covering construction in Appendix A.2, converting a maximum auxiliary matching of size $\mu$ into boundary rules of total scaled weight at most $4\mu + 4u + 2u_{\mathrm{sa}}$.
-- source:
--   A Uniform Improvement on the Triangle Packing to Covering Ratio Below 8/3 (2026), Appendix A.2 (Proposition A.2) / TuzaCore.lean

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_1b.hex_22.Def_TuzaBelowEightThirds_TuzaCore_part1
import Definitions.hex_92.hex_a3.Def_TuzaBelowEightThirds_TuzaCore_part2

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {α β : Type*}

theorem TuzaBelowEightThirds.TuzaEndToEnd.konig_bipartite [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (R : α → β → Prop) [DecidableRel R]
    (M : Finset (α × β)) (hM : IsBipMatching R M)
    (hmax : ∀ M' : Finset (α × β), IsBipMatching R M' → M'.card ≤ M.card) :
    ∃ (CL : Finset α) (CR : Finset β),
      IsBipCover R CL CR ∧ CL.card + CR.card = M.card := by sorry
