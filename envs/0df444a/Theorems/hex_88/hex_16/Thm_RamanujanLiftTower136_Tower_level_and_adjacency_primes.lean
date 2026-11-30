-- Prove2me | Theorems.hex_88.hex_16.Thm_RamanujanLiftTower136_Tower_level_and_adjacency_primes
-- name    : RamanujanLiftTower136.Tower.level_and_adjacency_primes
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T19:01:06.835508+00:00
-- url     : https://prove2.me/theorems/8816c56e-11d4-5e7e-87f9-5fa0e71a1528
-- title:
--   Sections 1.5, 3.2: $Q$ and $P$ are prime ideals above $2$ and $p$, and $P\ne Q$
-- statement:
--   This formalizes the basic facts about the two prime ideals of $\mathcal O_F$ used in the construction (Sections 1.5 and 3.1–3.2). These are the level prime $Q=(2,\omega)$ and the adjacency prime $P=P_p=(p,\omega-s_p)$.
--
--   **Setting.** $F=\mathbb Q(\sqrt{17})$, $\mathcal O_F=\mathbb Z[\omega]$. A prime ideal $R$ lies above a rational prime $\ell$ if $R\cap\mathbb Z=\ell\mathbb Z$. Let $p\equiv1\pmod{17}$ be prime.
--
--   **Statement.**
--
--   1. $Q$ is a maximal (hence prime) ideal of $\mathcal O_F$ lying above $2$:
--   $$Q\cap\mathbb Z=2\mathbb Z .$$
--
--   2. $P$ is a maximal ideal of $\mathcal O_F$ lying above $p$:
--   $$P\cap\mathbb Z=p\mathbb Z .$$
--
--   3. $P\ne Q$.
--
--   Part 3 is the fact "$P\neq Q$" used in the proof of Proposition 4.2: the vertex idele supported at $Q$ commutes with the neighbor idele supported at $P$. So arithmetic at $P$ (the $p+1$ neighbors) and at $Q$ (binary precision and covers) are independent.
--
--   **Formalization Note** $R\cap\mathbb Z$ is the preimage `Ideal.comap` under the canonical map $\mathbb Z\to\mathcal O_F$.
-- source:
--   Strongly explicit Ramanujan 2-lift towers via Hilbert modular forms (mission paper), Section 1.5: 'We fix Q = (2, ω) once and for all, while P = (p, ω − s_p) depends on p ... The quotients are O_F/Q ≃ F_2, O_F/P ≃ F_p'; Section 3.1: 'We say R lies above a rational prime ℓ if R ∩ Z = ℓZ'; proof of Proposition 4.2: 'Because P ≠ Q, u commutes with t_j.'

import Definitions.hex_37.hex_07.Def_RamanujanLiftTower136_Tower_Ideals

namespace RamanujanLiftTower136.Tower
theorem level_and_adjacency_primes :
    Q.IsMaximal ∧ Q.comap (Int.castRingHom OF) = Ideal.span {(2 : ℤ)} ∧
    ∀ p : ℕ, admissible p →
      (P p).IsMaximal ∧ (P p).comap (Int.castRingHom OF) = Ideal.span {(p : ℤ)} ∧ P p ≠ Q := by sorry
end RamanujanLiftTower136.Tower
