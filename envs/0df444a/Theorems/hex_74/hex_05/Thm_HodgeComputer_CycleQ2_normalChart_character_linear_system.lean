-- Prove2me | Theorems.hex_74.hex_05.Thm_HodgeComputer_CycleQ2_normalChart_character_linear_system
-- name    : HodgeComputer.CycleQ2.normalChart_character_linear_system
-- status  : Open
-- author  : @pageman
-- created : 2026-11-24T00:02:55.075412+00:00
-- url     : https://prove2.me/theorems/7405ae1e-4da6-44d0-9df9-da4a7b87f553
-- title:
--   Graded linear system in a single sixth-root character
-- statement:
--   Let $F$ be the cyclic sextic. Write $\Delta$ for the two-monomial source and equip the ambient ring with the sixth-root weights $(2,1,0,3,2,1)$. A polynomial is of character $\chi$ when every monomial in its support has weight congruent to $\chi$ modulo $6$.
--
--   The claim is that there exist a nonzero homogeneous denominator $S$ of degree at least $2$, coprime to $F$, of some character $\chi$, homogeneous numerators $W_j$ of degree $\deg S+7$, and a homogeneous quotient $Q$ of degree $2\deg S+4$ and character $2\chi+1$, such that
--
--   $$\mathrm{chartDivergence}(S,W) - F^2 Q = -S^2\Delta.$$
--
--   The hypotheses are those of the graded linear system, with the character of $S$ and of $Q$ pinned so that $S^2\Delta$ and $F^2 Q$ lie in the same character class. Both monomials of $\Delta$ have character $1$, and $F$ has character $0$.
-- source:
--   Child of HodgeComputer.CycleQ2.normalChart_graded_linear_system, https://prove2.me/theorems/0582016f-408c-4e7a-90fd-8ea1ed63a4a8. Instance: hodge-computer/sextics data/cycle-q2/instance.rec at 83fbf5c9a0afe9136ce4f1ed324d085a2c899bd0.

import Definitions.hex_ae.hex_65.Def_HodgeComputerCycleQ2
import Definitions.hex_90.hex_da.Def_HodgeComputerNormalChart
import Definitions.hex_06.hex_fd.Def_HodgeComputerCycleQ2SparseSource
import Definitions.hex_52.hex_04.Def_HodgeComputerCycleQ2ChartDivergence
import Definitions.hex_84.hex_5c.Def_HodgeComputerCycleQ2GradedLinear
import Definitions.hex_b2.hex_73.Def_HodgeComputerCycleQ2Character

set_option autoImplicit false
open HodgeComputer HodgeComputer.CycleQ2

theorem HodgeComputer.CycleQ2.normalChart_character_linear_system :
    ∃ (S : AmbientPoly n) (W : Fin 5 → AmbientPoly n) (Q : AmbientPoly n) (χ : ZMod 6),
      S ≠ 0 ∧ S.IsHomogeneous S.totalDegree ∧ 2 ≤ S.totalDegree ∧
      IsRelPrime F S ∧
      (∀ j, (W j).IsHomogeneous (S.totalDegree + 7)) ∧
      Q.IsHomogeneous (2 * S.totalDegree + 4) ∧
      IsCharacter χ (S : AmbientPoly 5) ∧
      IsCharacter (2 * χ + 1) (Q : AmbientPoly 5) ∧
      gradedLinear S W Q = gradedInhomogeneous S := by
  sorry
