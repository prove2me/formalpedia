-- Prove2me | Theorems.hex_54.hex_e3.Thm_HodgeComputer_CycleQ2_normalChart_character_zero_degree_three_X2_cubed_impossible
-- name    : HodgeComputer.CycleQ2.normalChart_character_zero_degree_three_X2_cubed_impossible
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-01T10:23:27.264504+00:00
-- url     : https://prove2.me/theorems/54e36c9a-5495-5ea4-8ee2-bdd5428e01ea
-- statement:
--   **The monomial denominator $S=X_2^3$ admits no numerators: the degree-three character-zero NormalChart equation is infeasible for this denominator.**
--
--   Let $F$ be the cyclic sextic
--   $$F=X_0^6+\tfrac12X_0^3X_1X_3X_4+\tfrac12X_0X_2^3X_3X_5+X_1^6+\tfrac12X_1^3X_2X_4X_5+X_2^6+X_3^6+X_4^6+X_5^6$$, let
--   $$\Delta=-9X_0^6X_1^2X_2^3X_3^2X_4^2X_5+\tfrac12X_0X_1^2X_2^6X_3^3X_4^2X_5^2$$ be the two-monomial source, and equip $\mathbb{C}[X_0,\dots,X_5]$ with the sixth-root weights $w=(2,1,0,3,2,1)$. Since $X_2$ has weight $0$, the denominator $S=X_2^3$ is homogeneous of degree $3$, of character $0$, and coprime to $F$.
--
--   The statement asserts that there are **no** numerators $W_0,\dots,W_4$ of degree $10$ in characters $\mathrm{numeratorCharacter}\,j$ and no quotient $Q$ of degree $10$ in character $1$ with
--   $$\mathrm{chartDivergence}(X_2^3,W)-F^2Q=-X_2^6\Delta .$$
--
--   **Character-homogeneity.** Partial differentiation removes one factor of the differentiated variable and therefore shifts the sixth-root character by $-w_i$. Every term of the $j$-th summand of $\mathrm{chartDivergence}$ consequently has character $\mathrm{char}(W\,j)+2-w_{j+1}=\mathrm{numeratorCharacter}\,j+2-w_{j+1}=1$, so the entire equation is a single character-$1$ equation and all five numerator components enter it. The unknowns are therefore all degree-$10$ monomials $W\,j$ of character $\mathrm{numeratorCharacter}\,j$, that is $2516$ unknowns altogether.
--
--   **Finite-field certificate.** Work with the integral form $F_{\mathrm{int}}=2F$ and $\mathrm{src}_{\mathrm{int}}=4\Delta$; every term of the equation is then scaled by $4$ and the identity is unchanged. Reducing modulo $F^2$ (a single Gröbner divisor with leading monomial $X_0^{12}$) and clearing denominators gives an integer system $Au=b$ with
--
--   * $A$ of size $7796\times 2516$ (common denominator $4$, $57920$ nonzero entries), whose columns are the reduced chart-divergence values of the $2516$ unknowns;
--   * $b=\mathrm{NF}_{F^2}(X_2^6\cdot 4\Delta)=-36X_0^6X_1^2X_2^9X_3^2X_4^2X_5+2X_0X_1^2X_2^{12}X_3^3X_4^2X_5^2$, with two monomials.
--
--   Over $\mathbb F_{101}$ one has $\mathrm{rank}(A)=2516$, the number of columns, and $b\notin\mathrm{im}(A)$ (row $2535$ of the reduced system is a witness: a linear combination of the equations whose left-hand side vanishes while its right-hand side does not). Since the rank over $\mathbb Q$ dominates the rank over $\mathbb F_p$ for every prime and $A$ has $2516$ columns,
--   $$\mathrm{rank}_{\mathbb Q}(A)=2516,\qquad \mathrm{rank}_{\mathbb Q}[\,A\mid b\,]\ge 2517>2516,$$
--   so $b\notin\mathrm{im}(A)$ over $\mathbb Q$ and no rational numerators exist.
--
--   The certificate is a modular computation with an explicit witness row, not a numerical one. Exactness matters in general here: on the restricted $1001$-column block used in an earlier experiment the floating-point rank over $\mathbb{R}$ was $960$ against an exact rank of $1001$, so a numerical rank undercounts and misleads; for the full $2516$-column matrix the floating-point rank happens to agree with the exact one ($2516$), but the obstruction itself is exhibited only by the exact elimination, through the witness row.
-- source:
--   Refutation of HodgeComputer.CycleQ2.normalChart_character_zero_degree_three_X2_cubed (Prove2Me 26b82810-966d-465a-92ab-8c5860e9dc0c). Exact finite-field certificate on the FULL system: with F_int = 2F and src_int = 4*Delta, reduction modulo F^2 (monic Groebner divisor, leading monomial X0^12) gives A of size 7796 x 2516 over the integers with common denominator 4 (57920 nonzero entries) and b = NF(X2^6 * src_int) with two monomials. Over F_101, rank_Fp(A) = 2516 = number of columns, so rank_Q(A) = 2516, and b is not in im(A) over F_101 (witness row 2535), hence rank_Q[A|b] >= 2517 and b is not in im(A) over Q. All five numerator components enter the equation, which is a single character-1 equation.

import Definitions.hex_ae.hex_65.Def_HodgeComputerCycleQ2
import Definitions.hex_90.hex_da.Def_HodgeComputerNormalChart
import Definitions.hex_06.hex_fd.Def_HodgeComputerCycleQ2SparseSource
import Definitions.hex_52.hex_04.Def_HodgeComputerCycleQ2ChartDivergence
import Definitions.hex_84.hex_5c.Def_HodgeComputerCycleQ2GradedLinear
import Definitions.hex_b2.hex_73.Def_HodgeComputerCycleQ2Character
import Definitions.hex_b1.hex_49.Def_HodgeComputerCycleQ2NumeratorCharacter

set_option autoImplicit false
open HodgeComputer HodgeComputer.CycleQ2

theorem HodgeComputer.CycleQ2.normalChart_character_zero_degree_three_X2_cubed_impossible :
    ¬ ∃ (S : AmbientPoly n) (W : Fin 5 → AmbientPoly n) (Q : AmbientPoly n),
      S = (MvPolynomial.X (R := ℂ) (2 : Fin 6)) ^ (3 : ℕ) ∧
      S ≠ 0 ∧ S.IsHomogeneous 3 ∧ S.totalDegree = 3 ∧
      IsRelPrime F S ∧
      (∀ j, (W j).IsHomogeneous (3 + 7)) ∧
      Q.IsHomogeneous (2 * 3 + 4) ∧
      IsCharacter 0 (S : AmbientPoly 5) ∧
      IsCharacter 1 (Q : AmbientPoly 5) ∧
      (∀ j, IsCharacter (numeratorCharacter j) (W j : AmbientPoly 5)) ∧
      gradedLinear S W Q = gradedInhomogeneous S := by
  sorry
