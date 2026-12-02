-- Prove2me | Theorems.hex_82.hex_08.Thm_LefebvreVariations_mub_exists_sixteen
-- name    : LefebvreVariations.mub_exists_sixteen
-- status  : Proved
-- author  : @Secousses
-- created : 2026-11-27T07:16:51.634274+00:00
-- url     : https://prove2.me/theorems/8208ff42-312a-4350-95f8-edc58d26f4e2
-- title:
--   Lefebvre's variations, No. 285 — on a theme by Wootters and Fields: a complete set of seventeen mutually unbiased bases of C^16 exists
-- statement:
--   There exist seventeen orthonormal bases $B_0,\dots,B_{16}$ of $\mathbb{C}^{16}$, each $B_r=(b^r_0,\dots,b^r_{15})$, that are pairwise mutually unbiased:
--   $$
--   \bigl|\langle b^r_i,\,b^s_j\rangle\bigr|^2=\frac1{16}\qquad\text{for all } r\ne s \text{ and all } i,j\in\{0,\dots,15\}.
--   $$
--   That is, a complete set of $d+1=17$ mutually unbiased bases of $\mathbb{C}^d$ exists for $d=16=2^4$.
--
--   This is the case $d=16$ of the existence of complete sets of mutually unbiased bases in every prime-power dimension (Wootters-Fields). It is the first dimension that is a higher power of 2 beyond the cases 4 and 8; the construction over $\mathbb{F}_{16}$ partitions the 255 non-identity Pauli operators of four qubits into 17 maximal commuting families (a symplectic spread of $\mathbb{F}_{16}^2$), whose joint eigenbases are the 17 bases.
--
--   **Formalization Note** The statement is `∃ B : Fin 17 → Fin 16 → PureVec 16, IsMUBFamily B`, using the platform definition `DesignTest.IsMUBFamily` (every `B r` is an `Orthonormal` family in `EuclideanSpace ℂ (Fin 16)` and `‖inner (B r i) (B s j)‖ ^ 2 = 1 / 16` for `r ≠ s`); `PureVec 16` is the platform type of unit vectors of `ℂ^16`.
--
--   **Why this is a variation.** Variation on the open DesignTest.mub_exists_prime_power (complete sets of mutually unbiased bases in prime-power dimension). It is the case d = 16 = 2^4, with the parent's own definition IsMUBFamily; the platform already has d = 4, 8, 9 and the primes, and 16 is the next power of 2.
--
--   **Attribution.** This statement belongs to *Lefebvre's variations*, a series proposed by Erwan Lefebvre: each variation plays an open problem of the platform at its first non-trivial size, so that it can be settled and then reused to attack the open problem itself.
-- source:
--   W. K. Wootters and B. D. Fields, Optimal state-determination by mutually unbiased measurements, Ann. Physics 191 (1989) 363-381 (complete sets in prime-power dimension); the Pauli-spread form: S. Bandyopadhyay, P. O. Boykin, V. Roychowdhury and F. Vatan, Algorithmica 34 (2002) 512-528. (Both cited from memory; page numbers not verified.) Truth check: the author built the 17 spread subgroups {(x, m x)} and {(0,z)} of GF(16)^2 (x^4+x+1) as commuting Pauli families on 4 qubits, took joint eigenbases, and verified all 136 pairs of bases numerically (max deviation of |<b,b'>|^2 from 1/16 is 1.2e-11). Origin: the case d = 16 of the platform theorem DesignTest.mub_exists_prime_power (Kawachi-Nakata-Takeuchi, Testing State and Unitary Designs, Corollary 4.17).

import Mathlib
import Definitions.hex_a7.hex_2f.Def_DesignTest_IsMUBFamily

set_option autoImplicit false

namespace LefebvreVariations

/-- **A complete set of seventeen mutually unbiased bases of `ℂ¹⁶`**, the fourth power of the prime 2
(Wootters–Fields, *Optimal state-determination by mutually unbiased measurements*, Ann. Physics 191
(1989) 363–381, construction over `GF(16)`; equivalently the eigenbases of the 17 maximal commuting
sets of Pauli operators of four qubits that come from a symplectic spread of `GF(16)²`; Lawrence–Brukner–
Zeilinger 2002 and Bandyopadhyay–Boykin–Roychowdhury–Vatan, Algorithmica 34 (2002) 512–528, all cited
from memory). It is the case `d = 16` of `DesignTest.mub_exists_prime_power`. -/
theorem mub_exists_sixteen :
    ∃ B : Fin 17 → Fin 16 → DesignTest.PureVec 16, DesignTest.IsMUBFamily B := by
  sorry

end LefebvreVariations
