-- Prove2me | Theorems.hex_7c.hex_dc.Thm_SeymourMFMC_Binary_claim_5_22
-- name    : SeymourMFMC.Binary.claim_5_22
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T04:54:02.279471+00:00
-- url     : https://prove2.me/theorems/7cdcc165-94cf-59cd-bad2-d25bae155cee
-- title:
--   Seymour (5.20)–(5.22): a non-critical replication
-- statement:
--   Let $\mathbf L$ be a minimal counterexample in the sense of (5.2)–(5.8) (the definition `MinCE`): a binary clutter with no $Q_6$ minor that does not pack, chosen with the minimality conditions of the paper, and write $\tau=\tau(\mathbf L)$. Let $u_i\in U_i^*$, $u_j\in U_j^*$ ($Z_i\ne Z_j$) with $u_i\Rightarrow u_j$, and $x_i\in Z_i$. Let $\mathbf L'$ be obtained by deleting $u_i$ and replicating $x_i$ and $u_j$, i.e. $\mathbf L'=\mathbf L_w$ with $w(u_i)=0$, $w(x_i)=w(u_j)=2$ and $w=1$ elsewhere. Then $\tau(\mathbf L')=\tau$ (5.20), and $\mathbf L'$ is not critical (5.22): some $y\in Z_j$ lies in no member $B$ of $b(\mathbf L)$ with $w(B)=\tau$.
--
--   **Formalization Note** Replicated clutters are expressed through weights; `MinCE` bundles the minimality conditions (5.2)–(5.8).
-- source:
--   Seymour 1977, The Matroids with the Max-Flow Min-Cut Property, J. Combin. Theory Ser. B 23, 189-222, https://doi.org/10.1016/0095-8956(77)90031-4, pp. 214-216, (5.20)-(5.22)

import Mathlib
import Definitions.hex_7a.hex_89.Def_SMFC_Sec5
import Definitions.hex_7f.hex_f6.Def_SeymourMFMC_Binary_mb
import Definitions.hex_f9.hex_b3.Def_SeymourMFMC_Binary_IsCircuit

namespace SeymourMFMC.Binary

/-- Seymour 1977, (5.20)–(5.22), pp. 214–215: let `uᵢ ∈ Uᵢ*`, `uⱼ ∈ Uⱼ*` (`i ≠ j`),
`uᵢ ⇒ uⱼ`, `xᵢ ∈ Zᵢ`, and let `L'` be obtained by deleting `uᵢ` and replicating `xᵢ` and `uⱼ`,
i.e. `L' = L_w` with the weight `w` below. Then `τ(L') = τ` (5.20), and `L'` is not critical
(5.22): some `y ∈ Zⱼ` lies in no member of `b(L)` of minimum `w`-weight. -/
theorem claim_5_22 {α : Type*} [DecidableEq α] (L : Finset (Finset α)) (hL : MinCE L)
    (Zi Zj : Finset α) (hZi : Zi ∈ Zblocks L) (hZj : Zj ∈ Zblocks L) (hij : Zi ≠ Zj)
    (u v xi : α) (hu : u ∈ Ustar L Zi) (hv : v ∈ Ustar L Zj) (huv : Imp L Zi u v)
    (hxi : xi ∈ Zi) :
    tauW L (fun a => if a = u then 0 else if a = xi ∨ a = v then 2 else 1) = tau L ∧
      ∃ y ∈ Zj, ∀ B ∈ blocker L, y ∈ B →
        ∑ a ∈ B, (fun a => if a = u then 0 else if a = xi ∨ a = v then 2 else 1) a ≠ tau L := by
  sorry
end SeymourMFMC.Binary
