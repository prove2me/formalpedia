-- Prove2me | Theorems.hex_b8.hex_bf.Thm_CitySIS_isis_le_sis
-- name    : CitySIS.isis_le_sis
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:30:59.83192+00:00
-- url     : https://prove2.me/theorems/b8bf11d1-13e4-501f-9010-84f9211147be
-- title:
--   Inhomogeneous SIS is no easier than SIS
-- statement:
--   Setting: $q \ge 1$ is any modulus, $A$ is uniform in $\mathbb{Z}_q^{n \times \iota}$ with $m = |\iota|$, $f_A(x) = Ax \bmod q$ on $x \in \{0,1\}^\iota$, and adversaries are arbitrary functions of their inputs and of a uniform coin from a finite set. An $\mathrm{ISIS}_\beta$ solver $B$ receives $A$ and a uniform target $u \in \mathbb{Z}_q^n$ and wins if its output $z \in \mathbb{Z}^\iota$ has $\lVert z\rVert_\infty \le \beta$ and $Az \equiv u \pmod q$. Let $\mathsf{isisRed}(B)$ sample $x \in \{0,1\}^\iota$ uniformly, run $B$ on $(A, Ax)$ to get $z$, and output $x - z$. Then for every $\beta \ge 0$ and every $B$, $$\mathsf{Adv}^{\mathrm{isis}}_\beta(B) \le \mathsf{Adv}^{\mathrm{sis}}_{\beta+1}(\mathsf{isisRed}(B)) + \tfrac12\sqrt{q^n/2^m} + \frac{q^n}{2^m}.$$ The constants in the loss are those of this formalization.
-- source:
--   Standard relation between ISIS and SIS; see D. Micciancio, O. Regev, Worst-case to average-case reductions based on Gaussian measures, SIAM J. Comput. 2007, https://doi.org/10.1137/S0097539705447360; C. Gentry, C. Peikert, V. Vaikuntanathan, Trapdoors for hard lattices and new cryptographic constructions, STOC 2008, https://eprint.iacr.org/2007/432 (constants ours) (cited by content; internal numbering not checked)

import Mathlib
import Definitions.hex_cc.hex_05.Def_CitySIS

namespace CitySIS

/-- **Inhomogeneous SIS is at least as hard as SIS.** For every `ISIS_β` solver `B`, the fixed
`SIS_{β+1}` solver `isisRed B` (sample `x ∈ {0,1}^ι`, run `B` on the target `A x`, output
`x - z`) satisfies
`Adv_ISIS_β(B) ≤ Adv_SIS_{β+1}(isisRed B) + (1/2) · √(q ^ n / 2 ^ |ι|) + q ^ n / 2 ^ |ι|`. -/
theorem isis_le_sis {q n : ℕ} [NeZero q] {ι : Type} [Fintype ι] [DecidableEq ι]
    (β : ℕ) (B : ISISAdv q n ι) :
    advISIS β B ≤ advSIS (β + 1) (isisRed B) +
      (1 / 2) * Real.sqrt ((q : ℝ) ^ n / 2 ^ Fintype.card ι) +
      (q : ℝ) ^ n / 2 ^ Fintype.card ι := by
  sorry

end CitySIS
