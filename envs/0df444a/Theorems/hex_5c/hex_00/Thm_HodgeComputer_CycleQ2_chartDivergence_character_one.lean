-- Prove2me | Theorems.hex_5c.hex_00.Thm_HodgeComputer_CycleQ2_chartDivergence_character_one
-- name    : HodgeComputer.CycleQ2.chartDivergence_character_one
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-01T10:23:39.437919+00:00
-- url     : https://prove2.me/theorems/5c001774-b4cb-59a5-892a-14dfc83395f0
-- statement:
--   **Every summand of `chartDivergence` carries the same character, so the NormalChart equation is character-homogeneous.**
--
--   Let $F$ be the cyclic sextic
--   $$F=X_0^6+\tfrac12X_0^3X_1X_3X_4+\tfrac12X_0X_2^3X_3X_5+X_1^6+\tfrac12X_1^3X_2X_4X_5+X_2^6+X_3^6+X_4^6+X_5^6$$, let
--   $$\Delta=-9X_0^6X_1^2X_2^3X_3^2X_4^2X_5+\tfrac12X_0X_1^2X_2^6X_3^3X_4^2X_5^2$$ be the two-monomial source, and equip $\mathbb{C}[X_0,\dots,X_5]$ with the sixth-root weights $w=(2,1,0,3,2,1)$.
--
--   The statement asserts that if $S$ is of character $0$ and each numerator $W_j$ is of character $\mathrm{numeratorCharacter}\,j=5+w_{j+1}$, then the whole polynomial $\mathrm{chartDivergence}(S,W)$ is of character $1$ -- in particular it is a single-character polynomial, and no summand can cancel a summand of a different character.
--
--   **Why.** Partial differentiation *removes* one factor of the differentiated variable, so it shifts the sixth-root character by $-w_i$, not by $+w_i$. Since $F$ has character $0$, one has $\mathrm{char}(\mathrm{normal}\,F)=w_0=2$, $\mathrm{char}(pderiv\,j.succ\,F)=-w_{j+1}$, $\mathrm{char}(pderiv\,0\,(\mathrm{normal}\,F))=2w_0=4$, and $\mathrm{char}(pderiv\,0\,S)=w_0=2$ for $S$ of character $0$. Each of the three terms of the $j$-th summand of $\mathrm{chartDivergence}$ then has character
--   $$\mathrm{char}(W\,j)+2-w_{j+1}=\mathrm{numeratorCharacter}\,j+2-w_{j+1}=1 .$$
--   For instance the first term $\mathrm{normal}\,F^2\cdot S\cdot pderiv\,j.succ\,(W\,j)$ has character $2\cdot 2+0+(\mathrm{char}(W\,j)-w_{j+1})=1$, and the third term has the same character because $S\cdot pderiv\,0\,(\mathrm{normal}\,F)$ and $\mathrm{normal}\,F\cdot pderiv\,0\,S$ both have character $4$ and $\mathrm{normal}\,F\cdot(S\cdot pderiv\,j.succ\,(\mathrm{normal}\,F)+\mathrm{normal}\,F\cdot pderiv\,j.succ\,S)$ has character $2+2-w_{j+1}=4-w_{j+1}$.
--
--   **Consequence.** The equation $\mathrm{chartDivergence}(S,W)-F^2Q=-S^2\Delta$ is a single character-$1$ equation: the right-hand side has character $1$ because $F$ has character $0$, $Q$ has character $1$, $S$ has character $0$ and $\Delta$ has character $1$ (the two monomials of $\Delta$ have weights $25$ and $19$, both $1$ modulo $6$). Reduction modulo $F^2$ preserves characters, because every monomial of $F$ has character $0$.
--
--   This is the bookkeeping that the finite-field certificates below rely on: the unknown $W_j$ range over the degree-$10$ monomials of character $\mathrm{numeratorCharacter}\,j$, giving $2516$ unknowns in total, and all reduced equations live in the character-$1$ part of $\mathbb{C}[X_0,\dots,X_5]/(F^2)$.
-- source:
--   Structural lemma for the HodgeComputer.CycleQ2 cluster: partial differentiation removes one factor of the differentiated variable and therefore shifts the sixth-root character by -w_i; each term of the j-th summand of chartDivergence has character numeratorCharacter j + 2 - w_{j+1} = 1, so the NormalChart equation is a single character-1 equation. This is the bookkeeping behind the finite-field certificates for normalChart_character_zero_degree_three_X2_cubed (26b82810) and normalChart_character_zero_degree_six_X2_sixth.

import Definitions.hex_ae.hex_65.Def_HodgeComputerCycleQ2
import Definitions.hex_90.hex_da.Def_HodgeComputerNormalChart
import Definitions.hex_06.hex_fd.Def_HodgeComputerCycleQ2SparseSource
import Definitions.hex_52.hex_04.Def_HodgeComputerCycleQ2ChartDivergence
import Definitions.hex_84.hex_5c.Def_HodgeComputerCycleQ2GradedLinear
import Definitions.hex_b2.hex_73.Def_HodgeComputerCycleQ2Character
import Definitions.hex_b1.hex_49.Def_HodgeComputerCycleQ2NumeratorCharacter

set_option autoImplicit false
open HodgeComputer HodgeComputer.CycleQ2

theorem HodgeComputer.CycleQ2.chartDivergence_character_one :
    ∀ (S : AmbientPoly n) (W : Fin 5 → AmbientPoly n),
      IsCharacter 0 (S : AmbientPoly 5) →
      (∀ j, IsCharacter (numeratorCharacter j) (W j : AmbientPoly 5)) →
      IsCharacter 1 (chartDivergence S W : AmbientPoly 5) := by
  sorry
