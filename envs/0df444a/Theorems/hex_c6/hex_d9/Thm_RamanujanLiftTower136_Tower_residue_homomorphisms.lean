-- Prove2me | Theorems.hex_c6.hex_d9.Thm_RamanujanLiftTower136_Tower_residue_homomorphisms
-- name    : RamanujanLiftTower136.Tower.residue_homomorphisms
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T17:32:10.256373+00:00
-- url     : https://prove2.me/theorems/c6d97da7-d0d6-4be2-bf33-d3c40fe0cabf
-- title:
--   §3.2: $a+b\omega\mapsto a+bs$ is multiplicative for any root $s$ of $X^2-X-4$; $\eta\rho=2$; roots $0,1$ mod 2
-- statement:
--   This formalizes the algebra behind Sections 3.1–3.2: substituting a root of $X^2-X-4$ for $\omega$ defines a ring homomorphism out of $\mathcal O_F=\mathbb Z[\omega]$. Such homomorphisms produce the prime ideals $Q$, $Q'$ above $2$ and $P$ above $p$.
--
--   **Statement.**
--
--   1. **Substitution is multiplicative.** In $\mathcal O_F$ we have
--   $$(a+b\omega)(c+d\omega)=(ac+4bd)+(ad+bc+bd)\,\omega .$$
--   In any commutative ring $R$ containing a root $s$ of $X^2-X-4$, the same identity holds with $\omega$ replaced by $s$:
--   $$(a+bs)(c+ds)=(ac+4bd)+(ad+bc+bd)\,s .$$
--   Hence $a+b\omega\mapsto a+bs$ is a ring homomorphism $\mathcal O_F\to R$.
--
--   2. **$\omega$ is a root.** In $F$, $\omega^2-\omega-4=0$.
--
--   3. **The dyadic generators.** $\eta=\omega+2$, $\rho=3-\omega$, and $\eta\rho=2$ in $F$, as in (3.1)–(3.2).
--
--   4. **Two roots modulo 2.** In $\mathbb F_2$, both $0$ and $1$ are roots of $X^2-X-4$, and they are distinct. The resulting surjections $a+b\omega\mapsto a$ and $a+b\omega\mapsto a+b$ have kernels $Q=(2,\omega)$ and $Q'=(2,\omega-1)$, so $\mathcal O_F/Q\simeq\mathcal O_F/Q'\simeq\mathbb F_2$. These are distinct, since $\omega\in Q$ but $\omega\notin Q'$.
--
--   For a prime $p\equiv1\pmod{17}$, the same substitution at the root $s_p\in\mathbb F_p$ gives the map $a+b\omega\mapsto a+bs_p$ whose kernel is $P$ in (3.3).
--
--   **Formalization Note** `omega`, `eta`, `rho` are the platform's elements of $F=\mathbb Q(\sqrt{17})$; elements of $\mathcal O_F$ are written as $a+b\omega$ with $a,b\in\mathbb Z$.
-- source:
--   Strongly explicit Ramanujan 2-lift towers via Hilbert modular forms (mission paper), Sections 3.1-3.2: '(3.1) ... ω^2 − ω − 4 = 0'; 'The polynomial X^2 − X − 4 reduces modulo 2 to X(X − 1). Substituting either root defines a surjective ring homomorphism O_F → F2 ... Q = (2, ω), Q′ = (2, ω − 1)'; 'The identities ηρ = 2 ...'; (3.3) 'the map a + bω ↦ a + bs_p (mod p) has kernel P'

import Definitions.hex_0d.hex_4f.Def_RamanujanLiftTower136_Tower_Arithmetic

namespace RamanujanLiftTower136.Tower
theorem residue_homomorphisms :
    (∀ (R : Type) [CommRing R] (s : R), s ^ 2 - s - 4 = 0 → ∀ a b c d : ℤ,
      ((a : R) + b * s) * ((c : R) + d * s) =
        ((a * c + 4 * b * d : ℤ) : R) + ((a * d + b * c + b * d : ℤ) : R) * s) ∧
    omega ^ 2 - omega - 4 = 0 ∧
    (eta = omega + 2 ∧ rho = 3 - omega ∧ eta * rho = 2) ∧
    ((0 : ZMod 2) ^ 2 - 0 - 4 = 0 ∧ (1 : ZMod 2) ^ 2 - 1 - 4 = 0 ∧ (0 : ZMod 2) ≠ 1) := by sorry
end RamanujanLiftTower136.Tower
