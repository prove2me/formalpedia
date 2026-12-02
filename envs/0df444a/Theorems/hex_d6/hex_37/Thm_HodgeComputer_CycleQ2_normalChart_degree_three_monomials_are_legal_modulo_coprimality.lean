-- Prove2me | Theorems.hex_d6.hex_37.Thm_HodgeComputer_CycleQ2_normalChart_degree_three_monomials_are_legal_modulo_coprimality
-- name    : HodgeComputer.CycleQ2.normalChart_degree_three_monomials_are_legal_modulo_coprimality
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-01T20:12:15.974364+00:00
-- url     : https://prove2.me/theorems/d637f859-2b10-59cb-b118-05c3958f34c8
-- statement:
--   **The ten stratum monomials are legal denominators, except for coprimality.**
--
--   The parent `HodgeComputer.CycleQ2.normalChart_character_zero_degree_three` asks for a
--   denominator $S$ with
--   $$S\neq 0,\quad S \text{ homogeneous of degree }3,\quad \deg S=3,\quad \gcd(F,S)=1,\quad \mathrm{char}(S)=0,$$
--   together with numerators $W_0,\dots,W_4$ and a quotient $Q$ satisfying
--   $$\mathrm{gradedLinear}\,S\,W\,Q=\mathrm{gradedInhomogeneous}\,S .$$
--
--   Four of those five conditions on $S$ are *local* (they are checked monomial by monomial):
--   $S$ is nonzero, every monomial of $S$ has total degree $3$, and every monomial of $S$
--   has sixth-root weight $0 \bmod 6$.  Only $\gcd(F,S)=1$ is global.
--
--   The theorem below checks the local conditions for each of the ten monomials
--   $$X_0^3,\ X_0^2X_4,\ X_0X_1X_3,\ X_0X_3X_5,\ X_0X_4^2,\ X_1X_3X_4,\ X_2^3,\ X_2X_3^2,\ X_3X_4X_5,\ X_4^3 .$$
--   Every one of them is nonzero, homogeneous of degree $3$, has total degree $3$ and has
--   sixth-root character $0$.
--
--   **Consequences.**
--
--   1. The parent\u2019s denominator conditions are satisfiable by *every* stratum monomial:
--      the coprimality is the only condition with content, so the parent fails (if it fails)
--      because of the numerators, not because of the legality of the denominator.
--   2. Together with `HodgeComputer.CycleQ2.normalChart_degree_three_character_zero_monomials`
--      (the stratum theorem) the parent\u2019s search space is pinned down exactly: the admissible
--      denominators are the $\mathbb C$-linear combinations of the ten monomials that are
--      coprime to $F$.
--   3. The coprimality is genuinely arithmetic.  $F$ contains the pure powers $X_i^6$ for
--      every $i$, so no single variable divides $F$ and $\gcd(F,X_j^{a})=1$; but a general
--      combination $\sum_i c_i m_i$ can be divisible by a variable, e.g. by $X_0$ as soon as
--      the coefficients of the monomials not divisible by $X_0$ vanish.
--
--   **Proof.**  Each monomial is `MvPolynomial.monomial d 1` with an exponent vector $d$; the
--   homogeneity is `MvPolynomial.isHomogeneous_monomial` together with `d.degree = 3`, the
--   total degree is `IsHomogeneous.totalDegree`, and the sixth-root character is computed from
--   the weights $w=(2,1,0,3,2,1)$ (the ten weight sums are $6,6,6,6,6,6,0,6,6,6$).
--   The proof file is `Sol_Legality.lean`.
-- source:
--   Lean 4 proof of the L5 partial closure of HodgeComputer.CycleQ2.normalChart_character_zero_degree_three (Prove2Me 127a2775-eb46-4bc2-ba17-a4373cc73077), elaborated against the platform's own Mathlib revision 0df444a360eaa60ab8c11dca51a86af692955474. The proof file is Sol_Legality.lean; the character sums are computed by decide.

import Definitions.hex_ae.hex_65.Def_HodgeComputerCycleQ2
import Definitions.hex_90.hex_da.Def_HodgeComputerNormalChart
import Definitions.hex_06.hex_fd.Def_HodgeComputerCycleQ2SparseSource
import Definitions.hex_52.hex_04.Def_HodgeComputerCycleQ2ChartDivergence
import Definitions.hex_84.hex_5c.Def_HodgeComputerCycleQ2GradedLinear
import Definitions.hex_b2.hex_73.Def_HodgeComputerCycleQ2Character
import Definitions.hex_b1.hex_49.Def_HodgeComputerCycleQ2NumeratorCharacter

set_option autoImplicit false
open HodgeComputer HodgeComputer.CycleQ2

theorem HodgeComputer.CycleQ2.normalChart_degree_three_monomials_are_legal_modulo_coprimality :
    ∀ (v : Fin 6 →₀ ℕ),
      (v = Finsupp.single 0 3 ∨
        v = Finsupp.single 0 2 + Finsupp.single 4 1 ∨
        v = Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 3 1 ∨
        v = Finsupp.single 0 1 + Finsupp.single 3 1 + Finsupp.single 5 1 ∨
        v = Finsupp.single 0 1 + Finsupp.single 4 2 ∨
        v = Finsupp.single 1 1 + Finsupp.single 3 1 + Finsupp.single 4 1 ∨
        v = Finsupp.single 2 3 ∨
        v = Finsupp.single 2 1 + Finsupp.single 3 2 ∨
        v = Finsupp.single 3 1 + Finsupp.single 4 1 + Finsupp.single 5 1 ∨
        v = Finsupp.single 4 3) →
      ((MvPolynomial.monomial v (1 : ℂ) : AmbientPoly 5) ≠ 0 ∧
        (MvPolynomial.monomial v (1 : ℂ) : AmbientPoly 5).IsHomogeneous 3 ∧
        (MvPolynomial.monomial v (1 : ℂ) : AmbientPoly 5).totalDegree = 3 ∧
        IsCharacter 0 (MvPolynomial.monomial v (1 : ℂ) : AmbientPoly 5)) := by
  sorry
