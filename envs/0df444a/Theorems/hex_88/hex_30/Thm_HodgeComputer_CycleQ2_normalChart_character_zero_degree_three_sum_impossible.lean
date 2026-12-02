-- Prove2me | Theorems.hex_88.hex_30.Thm_HodgeComputer_CycleQ2_normalChart_character_zero_degree_three_sum_impossible
-- name    : HodgeComputer.CycleQ2.normalChart_character_zero_degree_three_sum_impossible
-- status  : Open
-- author  : @pageman
-- created : 2026-12-01T11:06:44.47983+00:00
-- url     : https://prove2.me/theorems/88303bcf-a6f3-5a2c-89d3-6452c799b347
-- statement:
--   **Even the sum of all ten degree-three character-zero monomials is not a valid denominator.**
--
--   Let $F$ be the cyclic sextic
--   $$F=X_0^6+\tfrac12X_0^3X_1X_3X_4+\tfrac12X_0X_2^3X_3X_5+X_1^6+\tfrac12X_1^3X_2X_4X_5+X_2^6+X_3^6+X_4^6+X_5^6$$, let
--   $$\Delta=-9X_0^6X_1^2X_2^3X_3^2X_4^2X_5+\tfrac12X_0X_1^2X_2^6X_3^3X_4^2X_5^2$$ be the two-monomial source, and equip $\mathbb{C}[X_0,\dots,X_5]$ with the sixth-root weights $w=(2,1,0,3,2,1)$.
--
--   The degree-three character-zero stratum is spanned by exactly ten monomials,
--   $$X_0^3,\ X_0^2X_4,\ X_0X_1X_3,\ X_0X_3X_5,\ X_0X_4^2,\ X_1X_3X_4,\ X_2^3,\ X_2X_3^2,\ X_3X_4X_5,\ X_4^3,$$
--   and the statement concerns their **sum**
--   $$S_0=X_0^3+X_0^2X_4+X_0X_1X_3+X_0X_3X_5+X_0X_4^2+X_1X_3X_4+X_2^3+X_2X_3^2+X_3X_4X_5+X_4^3 .$$
--   Every monomial of $S_0$ has weight divisible by $6$, so $S_0$ is homogeneous of degree $3$ and of character $0$, and it is not a monomial.
--
--   The statement asserts that there are **no** numerators $W_0,\dots,W_4$ of degree $10$ in characters $\mathrm{numeratorCharacter}\,j$ and no quotient $Q$ of degree $10$ in character $1$ with
--   $$\mathrm{chartDivergence}(S_0,W)-F^2Q=-S_0^2\Delta .$$
--
--   **Finite-field certificate.** The equation is a single character-$1$ equation (partial differentiation removes one factor of the differentiated variable and therefore shifts the sixth-root character by $-w_i$, so every term of the $j$-th summand of $\mathrm{chartDivergence}$ has character $\mathrm{numeratorCharacter}\,j+2-w_{j+1}=1$). With $F_{\mathrm{int}}=2F$ and $\mathrm{src}_{\mathrm{int}}=4\Delta$, reduction modulo $F^2$ (monic Gröbner divisor, leading monomial $X_0^{12}$) gives an integer system $Au=b$ with
--
--   * $A$ of size $12745\times 2516$ (common denominator $4$), whose columns are the reduced chart-divergence values of the $2516$ unknowns;
--   * $b=\mathrm{NF}_{F^2}(S_0^2\cdot 4\Delta)$, the reduced source term.
--
--   Over $\mathbb F_{101}$ one has $\mathrm{rank}(A)=2516$, the number of columns, and $b\notin\mathrm{im}(A)$ (row $2516$ of the reduced system is a witness). Since the rank over $\mathbb Q$ dominates the rank over $\mathbb F_p$ for every prime and $A$ has $2516$ columns,
--   $$\mathrm{rank}_{\mathbb Q}(A)=2516,\qquad \mathrm{rank}_{\mathbb Q}[\,A\mid b\,]\ge 2517>2516,$$
--   so $b\notin\mathrm{im}(A)$ over $\mathbb Q$ and no rational numerators exist.
--
--   **Why this instance matters.** The two monomial instances $S=X_2^3$ and $S=X_2^6$ are special points of the stratum; $S_0$ is a genuinely non-monomial denominator spanning the whole character-zero cubic stratum, and it fails as well. The obstruction is therefore not an artefact of monomial denominators. The general parent statement, in which $S$ is an arbitrary degree-three character-zero polynomial, is *not* settled by this certificate.
-- source:
--   Refutation for a NON-MONOMIAL degree-three character-zero denominator: S_0 = X0^3 + X0^2 X4 + X0 X1 X3 + X0 X3 X5 + X0 X4^2 + X1 X3 X4 + X2^3 + X2 X3^2 + X3 X4 X5 + X4^3, the sum of the ten monomials spanning the character-zero cubic stratum. With F_int = 2F and src_int = 4*Delta, reduction modulo F^2 gives A of size 12745 x 2516 over the integers (common denominator 4) and b = NF(S_0^2 * src_int). Over F_101, rank_Fp(A) = 2516 = number of columns, so rank_Q(A) = 2516, and b is not in im(A) over F_101 (witness row 2516), hence rank_Q[A|b] >= 2517 and b is not in im(A) over Q. The obstruction is not an artefact of monomial denominators.

import Definitions.hex_ae.hex_65.Def_HodgeComputerCycleQ2
import Definitions.hex_90.hex_da.Def_HodgeComputerNormalChart
import Definitions.hex_06.hex_fd.Def_HodgeComputerCycleQ2SparseSource
import Definitions.hex_52.hex_04.Def_HodgeComputerCycleQ2ChartDivergence
import Definitions.hex_84.hex_5c.Def_HodgeComputerCycleQ2GradedLinear
import Definitions.hex_b2.hex_73.Def_HodgeComputerCycleQ2Character
import Definitions.hex_b1.hex_49.Def_HodgeComputerCycleQ2NumeratorCharacter

set_option autoImplicit false
open HodgeComputer HodgeComputer.CycleQ2

theorem HodgeComputer.CycleQ2.normalChart_character_zero_degree_three_sum_impossible :
    ¬ ∃ (S : AmbientPoly n) (W : Fin 5 → AmbientPoly n) (Q : AmbientPoly n),
      S = (MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (2 : ℕ) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (2 : ℕ) + (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) ^ (2 : ℕ) + (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) + (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (3 : ℕ) ∧
      S ≠ 0 ∧ S.IsHomogeneous 3 ∧ S.totalDegree = 3 ∧
      IsRelPrime F S ∧
      (∀ j, (W j).IsHomogeneous (3 + 7)) ∧
      Q.IsHomogeneous (2 * 3 + 4) ∧
      IsCharacter 0 (S : AmbientPoly 5) ∧
      IsCharacter 1 (Q : AmbientPoly 5) ∧
      (∀ j, IsCharacter (numeratorCharacter j) (W j : AmbientPoly 5)) ∧
      gradedLinear S W Q = gradedInhomogeneous S := by
  sorry
