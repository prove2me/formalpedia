-- Prove2me | Theorems.hex_69.hex_68.Thm_RamanujanLiftTower136_Tower_balanced_generator_arithmetic
-- name    : RamanujanLiftTower136.Tower.balanced_generator_arithmetic
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T02:47:32.579405+00:00
-- url     : https://prove2.me/theorems/69681bd6-43a8-58ae-9a7b-a7c293b409a5
-- title:
--   Balanced totally positive generator of $P_p$ (Lemma 7.1, arithmetic part)
-- statement:
--   Let $F=\mathbb Q(\sqrt{17})$, $\omega=\frac{1+\sqrt{17}}2$, $\varepsilon_0=4+\sqrt{17}$, and let $\tau_\pm(u+v\sqrt{17})=u\pm v\sqrt{17}$ be the two real embeddings. Let $p$ be a prime with $p\equiv1\pmod{17}$, let $s_p\in\{0,\dots,p-1\}$ be the smallest root of $s^2-s-4\equiv0\pmod p$, and let $P_p=(p,\omega-s_p)\subset\mathcal O_F$ be the prime ideal of equation (3.3).
--
--   Search the box $|a|,|b|\le 20\lceil\sqrt p\rceil$ for integer pairs $(a,b)$ satisfying the tests (7.2):
--   $$a^2+ab-4b^2=p,\qquad 2a+b>0,\qquad (2a+b)^2\le 68p,\qquad a+bs_p\equiv0\pmod p,$$
--   let $(a,b)$ be the lexicographically first solution, and put $\pi_p=a+b\omega$.
--
--   **Theorem (Lemma 7.1, arithmetic part).** For every such prime $p$:
--   1. the box contains a solution, so $(a,b)$ satisfies the tests (7.2);
--   2. $\pi_p$ is totally positive: $\tau_+(\pi_p)>0$ and $\tau_-(\pi_p)>0$;
--   3. $\pi_p$ generates $P_p$: $\pi_p\mathcal O_F=P_p$;
--   4. both embeddings are balanced:
--   $$\varepsilon_0^{-1}\sqrt p\;\le\;\tau_\pm(\pi_p)\;\le\;\varepsilon_0\sqrt p .$$
--
--   This is the arithmetic content of Lemma 7.1: a balanced totally positive generator of the prime $P_p$ exists and is found by the explicit finite search. The balance bound is what keeps the coefficients of the norm-$\pi_p$ quaternions small enough for the enumeration of Proposition 7.2.
--
--   **Formalization Note** The chosen pair is `balancedCoordinates p (smallerRoot p)` (the head of the lexicographically sorted list of box solutions), $\pi_p$ is `primeGenerator p`, and the ideal equality is stated as `principalIdeal π = idealAsModule (P p)` inside $F$. The algorithmic half of Lemma 7.1 (running time) is the separate statement `balancedAlgorithm`.
-- source:
--   Olga Kharlampovich, Igor Pak, Alina Vdovina, STOC 2027 submission #136, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/136.pdf, p.27-28, Lemma 7.1 (A balanced generator), equations (7.1)-(7.2) and its proof

import Definitions.hex_37.hex_07.Def_RamanujanLiftTower136_Tower_Ideals

namespace RamanujanLiftTower136.Tower

theorem balanced_generator_arithmetic : ∀ p : ℕ, admissible p →
    totallyPositive (primeGenerator p) ∧
    principalIdeal (primeGenerator p) = idealAsModule (P p) ∧
    (∀ y ∈ ({tauPlus (primeGenerator p), tauMinus (primeGenerator p)} : Set ℝ),
      (4 + Real.sqrt 17)⁻¹ * Real.sqrt p ≤ y ∧ y ≤ (4 + Real.sqrt 17) * Real.sqrt p) ∧
    generatorTest p (smallerRoot p) (balancedCoordinates p (smallerRoot p)) := by sorry

end RamanujanLiftTower136.Tower
