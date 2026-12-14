-- Prove2me | Theorems.hex_ac.hex_89.Thm_TCS7167BinaryISIS_isis_hard
-- name    : TCS7167BinaryISIS.isis_hard
-- status  : Open
-- author  : @Brian Carpenter
-- created : 2026-12-14T08:03:26.321548+00:00
-- url     : https://prove2.me/theorems/ac8950a6-4a55-535b-8b65-4d33f4f4265a
-- title:
--   Average-case binary ISIS is hard for uniform polynomial-time samplers
-- statement:
--   **Average-case binary ISIS is hard (assumption).** For every uniform polynomial-time sampler, the probability of finding a binary $x'$ with $Ax' \equiv t \pmod q$ is negligible. Here $A \in \mathbb{Z}_q^{n\times m}$ and $t \in \mathbb{Z}_q^n$ are uniform, with $n = 2^j$, $q = n^4$ and $m = 2n\log_2 q$.
--
--   This is the assumption behind Ajtai's one-way function (STOC 1996). Its $\ell_2$ form with $\beta = \sqrt m$ is supported by worst-case to average-case reductions from approximate short-vector problems on $n$-dimensional lattices, since $q = n^4 \ge \beta\,\omega(\sqrt{n\log n})$. It is a conjecture. Together with `TCS7167BinaryISIS.inversion_transfer` and `candidate_fp`, it implies that one-way functions exist, and hence that P ≠ NP.
-- source:
--   M. Ajtai, Generating hard instances of lattice problems, STOC 1996, pp. 99-108 (ECCC TR96-007), the function A x mod q on 0/1 vectors; C. Gentry, C. Peikert, V. Vaikuntanathan, Trapdoors for hard lattices and new cryptographic constructions, STOC 2008, https://eprint.iacr.org/2007/432 (inhomogeneous SIS). Instantiated with n = 2^j, q = 2^(4j), m = 8j 2^j. Target: TCS-7167, https://vaclavrozhon.github.io/atlas/index.html#TCS-7167

import Definitions.hex_84.hex_c3.Def_TCS7167_BinaryISIS

theorem TCS7167BinaryISIS.isis_hard : TCS7167BinaryISIS.ISISHard := by sorry
