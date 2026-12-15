-- Prove2me | Theorems.hex_ae.hex_97.Thm_HodgeComputer_CycleQ2_gradedLinear_implies_q_character_one_and_degree_ten
-- name    : HodgeComputer.CycleQ2.gradedLinear_implies_q_character_one_and_degree_ten
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-15T20:00:41.112088+00:00
-- url     : https://prove2.me/theorems/ae970049-2c83-58f5-9940-93635ff4bd76
-- statement:
--   **The two conditions on $Q$ are redundant.**
--
--   Let $F$ be the cyclic sextic, $S$ the denominator, $W_0,\dots,W_4$ the numerators and $Q$
--   the quotient, all in $\mathbb C[X_0,\dots,X_5]$, and let $\Delta$ be the two-monomial
--   source.  The platform's graded residue equation $(C)$ is
--   $$\mathrm{gradedLinear}(S,W,Q)=\mathrm{gradedInhomogeneous}(S),\qquad
--   \mathrm{gradedLinear}=\mathrm{chartDivergence}-F^2Q,\quad
--   \mathrm{gradedInhomogeneous}=-S^2\Delta,$$
--   that is,
--   $$F^2Q=\mathrm{chartDivergence}(S,W)+S^2\Delta .$$
--
--   The claim below is that **the two conditions on $Q$ - sixth-root character $1$, and
--   homogeneous of degree $10$ - are not extra hypotheses: they follow from $(C)$**.  Assume
--   that $S$ is homogeneous of degree $3$ with sixth-root character $0$, that each $W_j$ is
--   homogeneous of degree $10$ with character $\mathrm{numeratorCharacter}(j)$, and that
--   $(C)$ holds.  Then $Q$ has character $1$ and is homogeneous of degree $10$.
--
--   **Why, in two filtrations.**  The proof is linear in each filtration, and the two
--   filtrations are independent.
--
--   *Degrees (total degree).*  A partial derivative drops the total degree by one.  With
--   $\mathrm{normal}(F)$ of degree $5$, $F$ of degree $6$, $\Delta$ of degree $16$, $S$ of
--   degree $3$ and $W_j$ of degree $10$, each of the three groups of a summand of
--   $\mathrm{chartDivergence}$ has degree $22$:
--   $$10+3+9,\qquad 5+3+5+9,\qquad 12+10 .$$
--   So $P:=\mathrm{chartDivergence}(S,W)+S^2\Delta$ is homogeneous of degree $22$, while
--   $F^2$ is homogeneous of degree $12$.  Since $F^2$ is a non-zero-divisor in
--   $\mathbb C[X_0,\dots,X_5]$ (one evaluation of $F$ at $(1,1,1,1,1,1)$, where
--   $F=15/2\neq0$, is enough), the equation $F^2Q=P$ forces $Q$ to be homogeneous of degree
--   $22-12=10$.
--
--   *Characters (the sixth-root weight, modulo $6$).*  The sixth-root weights on
--   $(X_0,X_1,X_2,Y_0,Y_1,Y_2)$ are $(2,1,0,3,2,1)$; write $w$ for that weight.  Then $F$ has
--   weight $0$, $\mathrm{normal}(F)$ has weight $4$, $\Delta$ has weight $1$, and a partial
--   derivative in direction $i$ drops the weight by $w(i)$.  Under the hypotheses each group
--   of a summand of $\mathrm{chartDivergence}(S,W)$ has weight $1$:
--   $$8+0+5,\qquad 4+0-w(j{+}1)+(3+w(j{+}1)),\qquad (2-w(j{+}1))+(5+w(j{+}1)),$$
--   all congruent to $1$ modulo $6$.  So $P$ has weight $1$ and $F^2$ has weight $0$, and the
--   same cancellation gives $Q$ weight $1$.
--
--   **Consequences.**
--
--   1. Every card that lists the character of $Q$ and the degree of $Q$ among its hypotheses
--      lists them redundantly: deleting them does not change what has to be proved, and the
--      search space over $(S,W,Q)$ does not shrink when they are imposed.
--   2. In particular the homogeneous carrier system
--      'HodgeComputer.CycleQ2.normalChart_denomX2Cubed_carrier_system' (Prove2Me 8cd02786)
--      and its homogeneous half
--      'HodgeComputer.CycleQ2.normalChart_denomX2Cubed_carrier_homogeneous'
--      (Prove2Me 9d19b37c) do not need to re-check the character of $Q$: it is forced by the
--      equation, so any solution of the equation automatically has character $1$ and degree
--      $10$.
--   3. The redundancy is *linear* and *local*: one cancellation in each filtration, and the
--      only global input is that $F^2$ is a non-zero-divisor.
-- source:
--   Lean 4 proof that the two conditions on Q in the CycleQ2 graded residue system are redundant, i.e. consequences of the graded-linear equation itself. Elaborated against the platform's own Mathlib revision 0df444a360eaa60ab8c11dca51a86af692955474; the proof file is Sol_L7Redundancy.lean and depends only on the axioms [propext, Classical.choice, Quot.sound].

import Definitions.hex_ae.hex_65.Def_HodgeComputerCycleQ2
import Definitions.hex_90.hex_da.Def_HodgeComputerNormalChart
import Definitions.hex_06.hex_fd.Def_HodgeComputerCycleQ2SparseSource
import Definitions.hex_52.hex_04.Def_HodgeComputerCycleQ2ChartDivergence
import Definitions.hex_84.hex_5c.Def_HodgeComputerCycleQ2GradedLinear
import Definitions.hex_b2.hex_73.Def_HodgeComputerCycleQ2Character
import Definitions.hex_b1.hex_49.Def_HodgeComputerCycleQ2NumeratorCharacter

set_option autoImplicit false
open HodgeComputer HodgeComputer.CycleQ2

theorem HodgeComputer.CycleQ2.gradedLinear_implies_q_character_one_and_degree_ten :
    ∀ (S : AmbientPoly n) (W : Fin 5 → AmbientPoly n) (Q : AmbientPoly n),
      S.IsHomogeneous 3 →
      IsCharacter 0 (S : AmbientPoly 5) →
      (∀ j, (W j).IsHomogeneous (3 + 7)) →
      (∀ j, IsCharacter (numeratorCharacter j) (W j : AmbientPoly 5)) →
      gradedLinear S W Q = gradedInhomogeneous S →
      IsCharacter 1 (Q : AmbientPoly 5) ∧ Q.IsHomogeneous (2 * 3 + 4) := by
  sorry
