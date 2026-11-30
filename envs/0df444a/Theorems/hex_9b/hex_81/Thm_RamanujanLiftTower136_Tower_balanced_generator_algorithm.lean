-- Prove2me | Theorems.hex_9b.hex_81.Thm_RamanujanLiftTower136_Tower_balanced_generator_algorithm
-- name    : RamanujanLiftTower136.Tower.balanced_generator_algorithm
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T02:47:59.264122+00:00
-- url     : https://prove2.me/theorems/9b818322-ef90-41d2-8779-37c2f6a9c77f
-- title:
--   Quasi-linear search for the balanced generator (Lemma 7.1, algorithmic part)
-- statement:
--   Let $p$ range over primes with $p\equiv1\pmod{17}$, given in binary together with the smallest root $s_p$ of $s^2-s-4\equiv0\pmod p$.
--
--   **Theorem (Lemma 7.1, algorithmic part).** There is a multi-tape Turing machine with finite alphabets that, on input $(p,s_p)$, outputs the lexicographically first pair $(a,b)$ with $|a|,|b|\le 20\lceil\sqrt p\rceil$ satisfying the tests (7.2) of the source,
--   $$a^2+ab-4b^2=p,\quad 2a+b>0,\quad (2a+b)^2\le68p,\quad a+bs_p\equiv0\pmod p,$$
--   and halts within $C\,p\,(\log p)^k$ steps, for constants $C,k$ independent of $p$.
--
--   This is the running-time claim of Lemma 7.1 ("It can be found deterministically in $O(p)\,\mathrm{poly}(\log p)$ bit operations"); together with the arithmetic part it yields the balanced generator used by Proposition 7.2.
--
--   **Formalization Note** The machine is a `TM2ComputableInTime` instance for the encoding `encodePre`/`balancedAnswer`, with time bound `C * p * (bitLength p)^k`; this is exactly the shared predicate `balancedAlgorithm`.
-- source:
--   Olga Kharlampovich, Igor Pak, Alina Vdovina, STOC 2027 submission #136, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/136.pdf, p.27-28, Lemma 7.1 (A balanced generator), equations (7.1)-(7.2) and its proof

import Definitions.hex_91.hex_43.Def_RamanujanLiftTower136_Tower_Computation

namespace RamanujanLiftTower136.Tower

theorem balanced_generator_algorithm : balancedAlgorithm := by sorry

end RamanujanLiftTower136.Tower
