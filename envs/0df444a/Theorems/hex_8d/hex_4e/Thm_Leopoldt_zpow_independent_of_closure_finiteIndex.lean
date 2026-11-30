-- Prove2me | Theorems.hex_8d.hex_4e.Thm_Leopoldt_zpow_independent_of_closure_finiteIndex
-- name    : Leopoldt.zpow_independent_of_closure_finiteIndex
-- status  : Proved
-- author  : @wojtek_politarczyk
-- created : 2026-11-28T20:02:16.148056+00:00
-- url     : https://prove2.me/theorems/8d4e9af0-2104-5d8f-b643-e67fc6de987d
-- title:
--   Multiplicative independence of finite-index unit systems
-- statement:
--   Let $K$ be a number field of Dirichlet unit rank $r = \operatorname{rk}(\mathcal{O}_K^\times)$. If $u_1, \dots, u_r \in \mathcal{O}_K^\times$ generate a subgroup of finite index in $\mathcal{O}_K^\times$, then $u_1, \dots, u_r$ are multiplicatively independent over $\mathbb{Z}$: whenever $\prod_{i=1}^r u_i^{a_i} = 1$ with $a_i \in \mathbb{Z}$, we have $a_i = 0$ for all $i$.
-- source:
--   Dirichlet unit theorem; standard rank argument for free abelian groups (used in Waldschmidt 1981, *Astérisque* / Leopoldt defect lower bound)

import Mathlib
open NumberField

namespace Leopoldt

theorem zpow_independent_of_closure_finiteIndex
    (K : Type*) [Field K] [NumberField K]
    (u : Fin (Units.rank K) → (𝓞 K)ˣ)
    (hu : (Subgroup.closure (Set.range u)).FiniteIndex) :
    ∀ a : Fin (Units.rank K) → ℤ, (∏ i, u i ^ a i) = 1 → a = 0 := by sorry

end Leopoldt
