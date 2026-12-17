-- Prove2me | Theorems.hex_d1.hex_75.Thm_CliffStabSim_Update_proposition_1
-- name    : CliffStabSim.Update.proposition_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:45:01.879047+00:00
-- url     : https://prove2.me/theorems/d1757783-4598-5bf7-9a68-284b1372e69c
-- title:
--   Proposition 1 — involutive Pauli action makes $D_C(E_P)$ commute or anticommute with $C$
-- statement:
--   Let $C\in\mathcal C^{(2)}$ be a Clifford operator and $E_P\in\mathcal P_n$ a Pauli operator. Suppose $C$ has **involutive Pauli action** on $E_P$, that is (Eq. (83))
--   $$CE_PC^\dagger=\pm C^\dagger E_PC .$$
--   Then the Pauli dressing $D_C(E_P):=E_PCE_P^\dagger C^\dagger$ (Eq. (78)) commutes or anticommutes with $C$:
--   $$C\,D_C(E_P)=\pm D_C(E_P)\,C .$$
--
--   This is the first step towards the condition (81) that every Pauli dressing commutes or anticommutes with every Clifford factor.
--
--   Differences from the source: none.
-- source:
--   Takada, Bartlett, Williamson, Exact efficient simulation of noisy logical magic states using Clifford stabilizers, arXiv:2609.16929v1, Proposition 1, Eqs. (83), (85), p. 15

import Mathlib
import Definitions.hex_8c.hex_f0.Def_CliffStabSim_Update_Pauli

open Matrix

namespace CliffStabSim.Update

/-- Proposition 1 (arXiv:2609.16929v1, p. 15): if a Clifford `C` has involutive Pauli action on a
Pauli `E_P` (Eq. (83): `C E_P C† = ± C† E_P C`), then the Pauli dressing
`D_C(E_P) = E_P C E_P† C†` (Eq. (78)) commutes or anticommutes with `C` (Eq. (85)). -/
theorem proposition_1 {n : ℕ} (C E : Op n) (hC : IsClifford C) (hE : IsPauli E)
    (hinv : C * E * Cᴴ = Cᴴ * E * C ∨ C * E * Cᴴ = -(Cᴴ * E * C)) :
    C * gcomm E C = gcomm E C * C ∨ C * gcomm E C = -(gcomm E C * C) := by sorry

end CliffStabSim.Update
