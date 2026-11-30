-- Prove2me | Theorems.hex_cc.hex_dd.Thm_SeymourMFMC_Binary_claim_5_24
-- name    : SeymourMFMC.Binary.claim_5_24
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T04:52:52.445041+00:00
-- url     : https://prove2.me/theorems/ccddf43d-d7d4-5614-a5c5-167a527e664f
-- title:
--   Seymour (5.24): $u_i\sim u_j$ gives a four-element circuit
-- statement:
--   Let $\mathbf L$ be a minimal counterexample in the sense of (5.2)–(5.8) (the definition `MinCE`): a binary clutter with no $Q_6$ minor that does not pack, chosen with the minimality conditions of the paper, and write $\tau=\tau(\mathbf L)$. If $u_i\in U_i^*$, $u_j\in U_j^*$ ($Z_i\ne Z_j$), $u_i\Rightarrow u_j$ and $u_j\Rightarrow u_i$, then there are $x_i\in Z_i$, $x_j\in Z_j$ such that $\{x_i,u_i,x_j,u_j\}$ is a circuit.
--
--   **Formalization Note** Replicated clutters are expressed through weights; `MinCE` bundles the minimality conditions (5.2)–(5.8).
-- source:
--   Seymour 1977, The Matroids with the Max-Flow Min-Cut Property, J. Combin. Theory Ser. B 23, 189-222, https://doi.org/10.1016/0095-8956(77)90031-4, p. 216, (5.24)

import Mathlib
import Definitions.hex_7a.hex_89.Def_SMFC_Sec5
import Definitions.hex_7f.hex_f6.Def_SeymourMFMC_Binary_mb
import Definitions.hex_f9.hex_b3.Def_SeymourMFMC_Binary_IsCircuit

namespace SeymourMFMC.Binary

/-- Seymour 1977, (5.24), p. 216: if `uᵢ ∈ Uᵢ*`, `uⱼ ∈ Uⱼ*` and `uᵢ ∼ uⱼ` (i.e. `uᵢ ⇒ uⱼ` and
`uⱼ ⇒ uᵢ`), there exist `xᵢ ∈ Zᵢ`, `xⱼ ∈ Zⱼ` with `{xᵢ, uᵢ, xⱼ, uⱼ}` a circuit. -/
theorem claim_5_24 {α : Type*} [DecidableEq α] (L : Finset (Finset α)) (hL : MinCE L)
    (Zi Zj : Finset α) (hZi : Zi ∈ Zblocks L) (hZj : Zj ∈ Zblocks L) (hij : Zi ≠ Zj)
    (u v : α) (hu : u ∈ Ustar L Zi) (hv : v ∈ Ustar L Zj) (huv : Imp L Zi u v)
    (hvu : Imp L Zj v u) :
    ∃ xi ∈ Zi, ∃ xj ∈ Zj, IsCircuit L {xi, u, xj, v} := by sorry
end SeymourMFMC.Binary
