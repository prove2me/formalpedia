-- Prove2me | Theorems.hex_bf.hex_e6.Thm_RamanujanLiftTower136_Tower_generators_algorithm
-- name    : RamanujanLiftTower136.Tower.generators_algorithm
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-11-29T03:01:08.613161+00:00
-- url     : https://prove2.me/theorems/bfe646ab-0390-53bf-b0f0-bf983a31d005
-- title:
--   Computing the generator table in time $O(p^2\,\mathrm{poly}\log p)$ (Proposition 7.2, algorithmic part)
-- statement:
--   Let $p$ range over primes with $p\equiv1\pmod{17}$, and let the input consist of $p$ in binary together with the balanced coordinates $(a,b)$ of the prime generator $\pi_p=a+b\omega$ (Lemma 7.1). Let $m^{(1)},\dots,m^{(d)}\in\mathbb Z^8$ be the sorted list of edge labels: the coordinate vectors, in the fixed basis $B$ of equation (7.3), of the quaternions $x$ with $\operatorname{nrd}(x)=\pi_p$ in the box (7.5) whose first nonzero coordinate is positive, listed in lexicographic order; and let $j\mapsto j^*$ be the reverse-label map.
--
--   **Theorem (Proposition 7.2, algorithmic part).** There are constants $C,k,H$ and a multi-tape Turing machine with finite alphabets that, from this input, outputs the binary encodings of all label vectors followed by the reverse-label table $j\mapsto j^*$, and halts within
--   $$C\,p^2\,(\log p)^k$$
--   steps. Moreover every label vector has an encoding of at most $H\log p$ bits.
--
--   This is the computational content of Proposition 7.2: the preprocessing table of $p+1$ generators and their reverse labels is computable in time $O(p^2\,\mathrm{poly}(\log p))$ with $O(\log p)$-bit entries.
--
--   **Formalization Note** The machine is a `TM2ComputableInTime` instance for `encodeGeneratorsInput`/`generatorsAnswer`, with time bound `C * p^2 * (bitLength p)^k` and coefficient-height bound `H * bitLength p`; this is exactly the shared predicate `generatorsAlgorithm`.
-- source:
--   Olga Kharlampovich, Igor Pak, Alina Vdovina, STOC 2027 submission #136, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/136.pdf, p.28, Proposition 7.2 (Computing the generators): running time O(p^2 poly(log p)), O(log p)-bit coefficient data, reverse-label table

import Definitions.hex_91.hex_43.Def_RamanujanLiftTower136_Tower_Computation

namespace RamanujanLiftTower136.Tower

theorem generators_algorithm : generatorsAlgorithm := by sorry

end RamanujanLiftTower136.Tower
