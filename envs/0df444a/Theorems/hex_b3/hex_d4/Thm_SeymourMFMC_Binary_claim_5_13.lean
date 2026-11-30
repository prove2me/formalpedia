-- Prove2me | Theorems.hex_b3.hex_d4.Thm_SeymourMFMC_Binary_claim_5_13
-- name    : SeymourMFMC.Binary.claim_5_13
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T04:52:52.995677+00:00
-- url     : https://prove2.me/theorems/b3d438e3-33f0-5cd4-985f-50ac2a94cb36
-- title:
--   Seymour (5.13): $A_1\triangle\cdots\triangle A_\tau=E(\mathbf L)-\{y,z\}$
-- statement:
--   Let $\mathbf L$ be a minimal counterexample in the sense of (5.2)–(5.8) (the definition `MinCE`): a binary clutter with no $Q_6$ minor that does not pack, chosen with the minimality conditions of the paper, and write $\tau=\tau(\mathbf L)$. If $y,z\in Z$ and $y\to z$, then there are $A_1,\dots,A_\tau\in\mathbf L$ with $A_1\triangle\cdots\triangle A_\tau=E(\mathbf L)-\{y,z\}$. Equivalently (by binarity), for every $B\in b(\mathbf L)$,
--
--   $$|B-\{y,z\}|\equiv\tau\pmod 2,$$
--
--   which is the form stated here.
--
--   **Formalization Note** Replicated clutters are expressed through weights; `MinCE` bundles the minimality conditions (5.2)–(5.8).
-- source:
--   Seymour 1977, The Matroids with the Max-Flow Min-Cut Property, J. Combin. Theory Ser. B 23, 189-222, https://doi.org/10.1016/0095-8956(77)90031-4, p. 211, (5.13)

import Mathlib
import Definitions.hex_7a.hex_89.Def_SMFC_Sec5
import Definitions.hex_7f.hex_f6.Def_SeymourMFMC_Binary_mb
import Definitions.hex_f9.hex_b3.Def_SeymourMFMC_Binary_IsCircuit

namespace SeymourMFMC.Binary

/-- Seymour 1977, (5.13), p. 211: if `y, z ∈ Z` and `y → z`, there are `A₁, …, A_τ ∈ L` with
`A₁ △ ⋯ △ A_τ = E(L) − {y, z}`; in parity form: every `B ∈ b(L)` satisfies
`|B − {y, z}| ≡ τ(L) (mod 2)`. -/
theorem claim_5_13 {α : Type*} [DecidableEq α] (L : Finset (Finset α)) (hL : MinCE L)
    (y z : α) (hy : y ∈ Zset L) (hz : z ∈ Zset L) (hyz : Arrow L y z) :
    ∀ B ∈ blocker L, (B \ {y, z}).card % 2 = tau L % 2 := by sorry
end SeymourMFMC.Binary
