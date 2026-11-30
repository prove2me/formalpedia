-- Prove2me | Theorems.hex_4f.hex_72.Thm_SeymourMFMC_Binary_hasQ6Minor_of_rep
-- name    : SeymourMFMC.Binary.hasQ6Minor_of_rep
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T04:52:55.009561+00:00
-- url     : https://prove2.me/theorems/4f723d53-62a8-57b9-a426-0e1ae3488898
-- title:
--   Replication creates no $Q_6$ minor
-- statement:
--   Let $\mathbf L$ be a clutter, $x\in E(\mathbf L)$ and $x'\notin E(\mathbf L)$, and let $\mathbf L'$ be obtained by replicating $x$ by $x'$, i.e. adding $(A-\{x\})\cup\{x'\}$ for each member $A\ni x$. If $\mathbf L'$ has a $Q_6$ minor then so does $\mathbf L$.
--
--   The paper uses this in (5.4): "replication will not introduce a new $Q_6$ minor".
-- source:
--   Seymour 1977, The Matroids with the Max-Flow Min-Cut Property, J. Combin. Theory Ser. B 23, 189-222, https://doi.org/10.1016/0095-8956(77)90031-4, p. 209, (5.4)

import Mathlib
import Definitions.hex_7a.hex_89.Def_SMFC_Sec5

namespace SeymourMFMC.Binary

/-- Replication does not create a `Q₆` minor (Seymour 1977, p. 209, used in (5.4)): if `x ∈ E(L)`,
`x' ∉ E(L)`, and the clutter obtained from `L` by replicating `x` as `x'` has a `Q₆` minor, then so
does `L`. -/
theorem hasQ6Minor_of_rep {α : Type*} [DecidableEq α] (L : Finset (Finset α)) (hL : IsClutter L)
    (x x' : α) (hx : x ∈ ground L) (hx' : x' ∉ ground L) (h : HasQ6Minor (rep L x x')) :
    HasQ6Minor L := by sorry
end SeymourMFMC.Binary
