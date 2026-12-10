-- Prove2me | Theorems.hex_8a.hex_5b.Thm_RamanujanLostNotebook_PartI_corollary_5_2_1
-- name    : RamanujanLostNotebook.PartI.corollary_5_2_1
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T07:03:35.702803+00:00
-- url     : https://prove2.me/theorems/8a5b9d3b-7258-4999-97e1-1a7f98d63a61
-- title:
--   Periodicity of restricted decomposition counts
-- statement:
--   G_r(j) consists of r-element subsets S of {0,…,m−1} whose ordered successive gaps are ≥2, max(S)−min(S)≤m−2, and sum(S) mod m=j; its cardinality counts each subset once. For positive r,m, d=gcd(r,m), 0≤k<d and 0≤ℓ<m/d, |Gᵣ(ℓd+k)|=|Gᵣ(k)|.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 5, Corollary 5.2.1, p. 129, Corollary 5.2.1.

import Mathlib
import Definitions.hex_f7.hex_23.Def_RamanujanLostNotebook_PartI_ch05_ch05G
import Definitions.hex_d9.hex_ff.Def_RamanujanLostNotebook_PartI_ch05_ch05Separated
open Filter Topology

namespace RamanujanLostNotebook.PartI
theorem corollary_5_2_1 (r m k l : ℕ) (hr : 0 < r) (hm : 0 < m)
    (hk : k < Nat.gcd r m) (hl : l < m / Nat.gcd r m) :
    (ch05G m r (l * Nat.gcd r m + k)).card = (ch05G m r k).card := by sorry
end RamanujanLostNotebook.PartI
