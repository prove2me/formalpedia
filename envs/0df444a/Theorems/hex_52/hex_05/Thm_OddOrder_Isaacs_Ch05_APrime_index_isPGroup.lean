-- Prove2me | Theorems.hex_52.hex_05.Thm_OddOrder_Isaacs_Ch05_APrime_index_isPGroup
-- name    : OddOrder.Isaacs.Ch05.APrime_index_isPGroup
-- status  : Proved
-- author  : @burkh4rt
-- created : 2026-11-12T05:29:18.978561+00:00
-- url     : https://prove2.me/theorems/52054227-462a-4feb-b0ad-fdb19f42c058
-- title:
--   The subgroup $A^p(G)$ has $p$-power index
-- statement:
--   Let $G$ be a finite group and $p$ a prime. Let $A^p(G)$ denote the intersection of all normal subgroups $K$ of $G$ with $G'\le K$ (containing the commutator subgroup) whose index is a power of $p$. Then there is $k\in\mathbb{N}$ with
--   $$[G:A^p(G)]=p^k.$$
--
--   **Formalization Note** $A^p(G)$ is `APrime p G`, defined as an infimum over normal subgroups containing `commutator G` with $p$-power index.
-- source:
--   Yawara Ishida, Lean 4 formalization of the Feit–Thompson (odd order) theorem, github.com/yawara/odd-order @ 20a6fccbb63c (Apache-2.0), https://github.com/yawara/odd-order/blob/20a6fccbb63c0b138acda9f7fafd798c42f9441b/OddOrder/Isaacs/Ch05_Transfer/Basic.lean#L1038-L1087

import Definitions.hex_25.hex_27.Def_OddOrder_GroupTheory_CyclicSubgroupUniqueness
import Definitions.hex_5b.hex_36.Def_OddOrder_Isaacs_Ch03_SplitExtensions_Main
import Definitions.hex_a4.hex_b6.Def_OddOrder_Isaacs_Ch04_Commutators_Main_CommutatorBasics
import Definitions.hex_dd.hex_c4.Def_OddOrder_Isaacs_Ch04_Commutators_Main_ThreeSubgroupsCoprime
import Definitions.hex_97.hex_3b.Def_OddOrder_Isaacs_Ch04_Commutators_Main_BaerTrick
import Definitions.hex_05.hex_bc.Def_OddOrder_Isaacs_Ch04_Commutators_Main_ChainNilpotent
import Definitions.hex_ba.hex_30.Def_OddOrder_Isaacs_Ch04_Commutators_ForwardFromCh03
import Definitions.hex_f4.hex_ed.Def_OddOrder_Isaacs_Ch04_Commutators_Main_ThreeSubgroups
import Definitions.hex_65.hex_a1.Def_OddOrder_Isaacs_Ch05_Transfer_Basic
import Mathlib.GroupTheory.Transfer
import Mathlib.GroupTheory.Focal
import Mathlib.GroupTheory.Schreier
import Mathlib.GroupTheory.SpecificGroups.ZGroup

open scoped commutatorElement

open scoped IsMulCommutative

namespace OddOrder.Isaacs.Ch05

open Pointwise

open scoped commutatorElement

variable {G : Type*} [Group G]

section

theorem APrime_index_isPGroup (p : ℕ) (G : Type*) [Group G] [Finite G] [Fact p.Prime] :
    ∃ k : ℕ, (APrime p G).index = p ^ k := by sorry

end

end OddOrder.Isaacs.Ch05
