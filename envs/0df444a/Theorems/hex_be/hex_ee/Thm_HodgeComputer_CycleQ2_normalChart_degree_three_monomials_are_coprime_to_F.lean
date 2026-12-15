-- Prove2me | Theorems.hex_be.hex_ee.Thm_HodgeComputer_CycleQ2_normalChart_degree_three_monomials_are_coprime_to_F
-- name    : HodgeComputer.CycleQ2.normalChart_degree_three_monomials_are_coprime_to_F
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-15T18:22:38.936668+00:00
-- url     : https://prove2.me/theorems/beee7ee4-d0dd-5dc1-93cc-d7236edd3ce2
-- statement:
--   **The ten stratum monomials are coprime to the cyclic sextic.**
--
--   Let $F$ be the cyclic sextic
--   $$F = X_0^6 + \tfrac12 X_0^3X_1X_3X_4 + \tfrac12 X_0X_2^3X_3X_5 + X_1^6 + \tfrac12 X_1^3X_2X_4X_5 + X_2^6 + X_3^6 + X_4^6 + X_5^6$$
--   in $\mathbb C[X_0,\dots,X_5]$, as the platform's `F`.
--
--   The parent `HodgeComputer.CycleQ2.normalChart_character_zero_degree_three` asks for a
--   denominator $S$ that is nonzero, homogeneous of degree $3$, of total degree $3$, **coprime
--   to $F$** and of sixth-root character $0$, together with numerators $W_0,\dots,W_4$ and a
--   quotient $Q$.  Four of those five conditions on $S$ are local - they are checked monomial
--   by monomial - and only the coprimality is global.
--
--   The ten degree-three character-zero stratum monomials are
--   $$X_0^3,\ X_0^2X_4,\ X_0X_1X_3,\ X_0X_3X_5,\ X_0X_4^2,\ X_1X_3X_4,\ X_2^3,\ X_2X_3^2,\ X_3X_4X_5,\ X_4^3 .$$
--   The claim below is that **each of them is coprime to $F$**: no non-unit divides both $F$
--   and the monomial.
--
--   **Why the family closes at once.**  A monomial has no prime divisors other than the
--   variables that occur in it, and each variable $X_i$ is prime in $\mathbb C[X_0,\dots,X_5]$.
--   So it is enough to certify *once* that no variable divides $F$.  For that, use the probe
--   point
--   $$p_i = (\text{the $i$-th coordinate } 0,\ \text{every other coordinate } 1) .$$
--   If $X_i$ divided $F$, then $F$ would vanish at every point with $X_i = 0$, hence in
--   particular at $p_i$; but
--   $$F(p_i) = \tfrac{11}{2} \neq 0 .$$
--   One probe per variable certifies the whole family, and the coprimality of a monomial is
--   then assembled from the coprimality of its variables by the product law for relative
--   primality.  The same argument shows that *every* nonzero monomial in $\mathbb C[X_0,\dots,X_5]$
--   is coprime to $F$, which is how the proof is organised.
--
--   **Consequences.**
--
--   1. Together with `HodgeComputer.CycleQ2.normalChart_degree_three_monomials_are_legal_modulo_coprimality`
--      (the other three legality conditions, already Proved) this closes the denominator-legality
--      leaf: every stratum monomial is a legal denominator for the parent.  The parent's failure,
--      if it fails, is a failure of the numerators, not of the legality of the denominator.
--   2. The denominator search space of the parent is exactly the $\mathbb C$-linear combinations of
--      the ten monomials that are coprime to $F$; the coprimality is now a proved local filter
--      rather than an open obligation.
--   3. The same probe argument works for any instance whose defining polynomial is nonzero at
--      the corresponding points, so the leaf is an instance of a general transport law: a local
--      certificate per variable, plus a product law, gives the global coprimality.
-- source:
--   Lean 4 proof of the coprimality half of the L5 denominator-legality leaf of HodgeComputer.CycleQ2.normalChart_character_zero_degree_three (Prove2Me 127a2775-eb46-4bc2-ba17-a4373cc73077), elaborated against the platform's own Mathlib revision 0df444a360eaa60ab8c11dca51a86af692955474. The proof file is Sol_L5Coprime.lean; the probe values F(p_i) = 11/2 are computed by norm_num.

import Definitions.hex_ae.hex_65.Def_HodgeComputerCycleQ2
import Definitions.hex_90.hex_da.Def_HodgeComputerNormalChart
import Definitions.hex_06.hex_fd.Def_HodgeComputerCycleQ2SparseSource
import Definitions.hex_52.hex_04.Def_HodgeComputerCycleQ2ChartDivergence
import Definitions.hex_84.hex_5c.Def_HodgeComputerCycleQ2GradedLinear
import Definitions.hex_b2.hex_73.Def_HodgeComputerCycleQ2Character
import Definitions.hex_b1.hex_49.Def_HodgeComputerCycleQ2NumeratorCharacter

set_option autoImplicit false
open HodgeComputer HodgeComputer.CycleQ2

theorem HodgeComputer.CycleQ2.normalChart_degree_three_monomials_are_coprime_to_F :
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
      IsRelPrime F (MvPolynomial.monomial v (1 : ℂ) : AmbientPoly n) := by
  sorry
