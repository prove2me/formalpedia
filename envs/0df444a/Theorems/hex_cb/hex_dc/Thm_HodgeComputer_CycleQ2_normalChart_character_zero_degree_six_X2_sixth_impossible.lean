-- Prove2me | Theorems.hex_cb.hex_dc.Thm_HodgeComputer_CycleQ2_normalChart_character_zero_degree_six_X2_sixth_impossible
-- name    : HodgeComputer.CycleQ2.normalChart_character_zero_degree_six_X2_sixth_impossible
-- status  : Open
-- author  : @pageman
-- created : 2026-12-01T10:50:31.777699+00:00
-- url     : https://prove2.me/theorems/cbdcdbc9-3698-53f6-b431-49d4c4342407
-- statement:
--   **The pole-order-two upgrade $S=X_2^6$ admits no numerators either.**
--
--   Let $F$ be the cyclic sextic
--   $$F=X_0^6+\tfrac12X_0^3X_1X_3X_4+\tfrac12X_0X_2^3X_3X_5+X_1^6+\tfrac12X_1^3X_2X_4X_5+X_2^6+X_3^6+X_4^6+X_5^6$$, let
--   $$\Delta=-9X_0^6X_1^2X_2^3X_3^2X_4^2X_5+\tfrac12X_0X_1^2X_2^6X_3^3X_4^2X_5^2$$ be the two-monomial source, and equip $\mathbb{C}[X_0,\dots,X_5]$ with the sixth-root weights $w=(2,1,0,3,2,1)$. The denominator $S=X_2^6=(X_2^3)^2$ is homogeneous of degree $6$, of character $0$, and coprime to $F$.
--
--   The statement asserts that there are **no** numerators $W_0,\dots,W_4$ of degree $13$ in characters $\mathrm{numeratorCharacter}\,j$ and no quotient $Q$ of degree $16$ in character $1$ with
--   $$\mathrm{chartDivergence}(X_2^6,W)-F^2Q=-X_2^{12}\Delta .$$
--
--   This is exactly the instance singled out by the upstream prescription for pole order two, where for $q=2$ the denominator $D^2$ may be necessary and $D=X_2^3$ is the degree-three candidate. The claim is that squaring the denominator does not rescue the cyclic-six instance.
--
--   **Finite-field certificate.** As above, the equation is a single character-$1$ equation (partial differentiation removes one factor of the differentiated variable, shifting the character by $-w_i$, and every term of the $j$-th summand of $\mathrm{chartDivergence}$ has character $\mathrm{numeratorCharacter}\,j+2-w_{j+1}=1$). With $F_{\mathrm{int}}=2F$ and $\mathrm{src}_{\mathrm{int}}=4\Delta$, reduction modulo $F^2$ and clearing denominators gives an integer system $Au=b$ with
--
--   * $A$ of size $15424\times 7143$ (common denominator $4$, $224848$ nonzero entries);
--   * $b=\mathrm{NF}_{F^2}(X_2^{12}\cdot 4\Delta)$, with two monomials.
--
--   Over $\mathbb F_{101}$ one has $\mathrm{rank}(A)=7143$, the number of columns, and $b\notin\mathrm{im}(A)$. Since the rank over $\mathbb Q$ dominates the rank over $\mathbb F_p$ for every prime and $A$ has $7143$ columns,
--   $$\mathrm{rank}_{\mathbb Q}(A)=7143,\qquad \mathrm{rank}_{\mathbb Q}[\,A\mid b\,]\ge 7144>7143,$$
--   so $b\notin\mathrm{im}(A)$ over $\mathbb Q$ and no rational numerators exist.
-- source:
--   Refutation of the pole-order-two upgrade of the cyclic-six instance: with S = X2^6, numerators of degree 13 and quotient of degree 16, reduction modulo F^2 gives A of size 15424 x 7143 over the integers (common denominator 4, 224848 nonzero entries) and b = NF(X2^12 * src_int). Over F_101, rank_Fp(A) = 7143 = number of columns, so rank_Q(A) = 7143, and b is not in im(A) over F_101, hence not over Q. The upstream rule 'at q = 2, D^2 may be necessary' does not rescue this instance at D = X2^3.

import Definitions.hex_ae.hex_65.Def_HodgeComputerCycleQ2
import Definitions.hex_90.hex_da.Def_HodgeComputerNormalChart
import Definitions.hex_06.hex_fd.Def_HodgeComputerCycleQ2SparseSource
import Definitions.hex_52.hex_04.Def_HodgeComputerCycleQ2ChartDivergence
import Definitions.hex_84.hex_5c.Def_HodgeComputerCycleQ2GradedLinear
import Definitions.hex_b2.hex_73.Def_HodgeComputerCycleQ2Character
import Definitions.hex_b1.hex_49.Def_HodgeComputerCycleQ2NumeratorCharacter

set_option autoImplicit false
open HodgeComputer HodgeComputer.CycleQ2

theorem HodgeComputer.CycleQ2.normalChart_character_zero_degree_six_X2_sixth_impossible :
    ¬ ∃ (S : AmbientPoly n) (W : Fin 5 → AmbientPoly n) (Q : AmbientPoly n),
      S = (MvPolynomial.X (R := ℂ) (2 : Fin 6)) ^ (6 : ℕ) ∧
      S ≠ 0 ∧ S.IsHomogeneous 6 ∧ S.totalDegree = 6 ∧
      IsRelPrime F S ∧
      (∀ j, (W j).IsHomogeneous (6 + 7)) ∧
      Q.IsHomogeneous (2 * 6 + 4) ∧
      IsCharacter 0 (S : AmbientPoly 5) ∧
      IsCharacter 1 (Q : AmbientPoly 5) ∧
      (∀ j, IsCharacter (numeratorCharacter j) (W j : AmbientPoly 5)) ∧
      gradedLinear S W Q = gradedInhomogeneous S := by
  sorry
