-- Prove2me | Theorems.hex_d9.hex_b3.Thm_Tao2026ADMM_table_one
-- name    : Tao2026ADMM.table_one
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T20:28:58.534427+00:00
-- url     : https://prove2.me/theorems/d9b3c352-c32f-57d6-b041-5a39d95757eb
-- title:
--   Table 1 and (B1): exact six-cycle interpolation values
-- statement:
--   <p_1, x_1 - x_{1+d}> = 667/1521, 3953/1521, 84382/507, 3290/1521, 1339771/1521 and <q_1, y_1 - y_{1+d}> = 5/3, 5342/39, 3553/39, 16/13, 1087/39 for d = 1..5; <p_1, x_1> = 267058/1521 and <q_1, y_1> = 1676/39.
-- source:
--   Min Tao, Short periodic counterexamples for multiplier-relaxed ADMM, arXiv:2612.20876 (2026), Appendix B, Table 1 and (B1)

import Definitions.hex_07.hex_78.Def_Tao2026ADMM_Defs
import Mathlib

namespace Tao2026ADMM

open scoped RealInnerProductSpace
open Filter Topology

theorem table_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : Fin 6 ⊕ Fin 6 → E) (hu : ∀ k l, ⟪u k, u l⟫ = (gramSix k l : ℝ)) :
    let y : Fin 6 → E := fun i => u (Sum.inl i)
    let z : Fin 6 → E := fun i => u (Sum.inr i)
    let x := cycleX (39/20) y z
    let p := cycleP (39/20) y z
    let q := cycleQ (39/20) y z
    ⟪p 0, x 0 - x 1⟫ = 667/1521 ∧ ⟪p 0, x 0 - x 2⟫ = 3953/1521 ∧
    ⟪p 0, x 0 - x 3⟫ = 84382/507 ∧ ⟪p 0, x 0 - x 4⟫ = 3290/1521 ∧
    ⟪p 0, x 0 - x 5⟫ = 1339771/1521 ∧
    ⟪q 0, y 0 - y 1⟫ = 5/3 ∧ ⟪q 0, y 0 - y 2⟫ = 5342/39 ∧ ⟪q 0, y 0 - y 3⟫ = 3553/39 ∧
    ⟪q 0, y 0 - y 4⟫ = 16/13 ∧ ⟪q 0, y 0 - y 5⟫ = 1087/39 ∧
    ⟪p 0, x 0⟫ = 267058/1521 ∧ ⟪q 0, y 0⟫ = 1676/39 := by
  sorry

end Tao2026ADMM
