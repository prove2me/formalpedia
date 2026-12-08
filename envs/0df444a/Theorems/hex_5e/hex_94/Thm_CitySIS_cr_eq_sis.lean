-- Prove2me | Theorems.hex_5e.hex_94.Thm_CitySIS_cr_eq_sis
-- name    : CitySIS.cr_eq_sis
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:30:48.187872+00:00
-- url     : https://prove2.me/theorems/5e94d9f1-0219-5e59-88e9-f453dffacb0b
-- title:
--   Collisions of Ajtai's function are exactly $\mathrm{SIS}_1$ solutions
-- statement:
--   Setting: $q \ge 1$ is any modulus, $A$ is uniform in $\mathbb{Z}_q^{n \times \iota}$ with $m = |\iota|$, $f_A(x) = Ax \bmod q$ on $x \in \{0,1\}^\iota$, and adversaries are arbitrary functions of their inputs and of a uniform coin from a finite set. For every collision finder $C$, let $\mathsf{crRed}(C)$ be the solver that runs $C$ on $A$ to get $(x, x')$ and outputs $z = x - x' \in \{-1,0,1\}^\iota$. Then $$\mathsf{Adv}^{\mathrm{cr}}(C) = \mathsf{Adv}^{\mathrm{sis}}_1(\mathsf{crRed}(C)),$$ where the left side is the probability that $x \ne x'$ and $Ax = Ax'$, and the right side is the probability that $z \ne 0$, $\lVert z\rVert_\infty \le 1$ and $Az \equiv 0 \pmod q$.
-- source:
--   M. Ajtai, Generating hard instances of lattice problems, STOC 1996, https://doi.org/10.1145/237814.237838; O. Goldreich, S. Goldwasser, S. Halevi, Collision-free hashing from lattice problems, 1996, https://eprint.iacr.org/1996/009 (cited by content; internal numbering not checked)

import Mathlib
import Definitions.hex_cc.hex_05.Def_CitySIS

namespace CitySIS

/-- **Collision resistance of Ajtai's function from SIS** (Ajtai 1996; Goldreich–Goldwasser–
Halevi 1996). For every collision finder `C`, the fixed `SIS_1` solver `crRed C`, which outputs
`x - x'`, succeeds exactly when `C` does. -/
theorem cr_eq_sis {q n : ℕ} [NeZero q] {ι : Type} [Fintype ι] [DecidableEq ι]
    (C : CRAdv q n ι) :
    advCR C = advSIS 1 (crRed C) := by
  sorry

end CitySIS
