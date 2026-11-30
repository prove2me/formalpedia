-- Prove2me | Theorems.hex_6b.hex_01.Thm_FourBlockIP350_NF_augment
-- name    : FourBlockIP350.NF.augment
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T16:35:34.5378+00:00
-- url     : https://prove2.me/theorems/6b01b21c-5109-5010-8353-b1d78ef5c58e
-- title:
--   Graver-best augmentation step for generalized $n$-fold programs
-- statement:
--   Let $I$ be a bounded generalized $n$-fold integer program
--   $$\min\{c^\top z : Qz=b,\ \ell\le z\le u,\ z\in\mathbb Z^{nK}\},$$
--   where $Q$ has $n$ bricks of $K\times K$ blocks whose entries have absolute value at most $\Delta$, and let $G=G(K,\Delta)$ be the Graver $\ell_1$ bound of `FourBlockIP350.NF.graver_l1`. Let $z,w$ be feasible points with $c^\top w<c^\top z$.
--
--   Then there are an exponent $j\in\mathbb N$ and an integer vector $g$ with
--   1. $\|g\|_1\le G$ and $Qg=0$;
--   2. $z+2^j g$ is feasible;
--   3. $2^j\le |w_c-z_c|$ for some coordinate $c$;
--   4. the improvement is a fixed fraction of the gap:
--   $$2\,(nK)\,(G+1)\cdot 2^j\,c^\top g\;\le\;c^\top w-c^\top z .$$
--
--   This is the augmentation step of Graver-best augmentation: among steps $\lambda g$ with $\lambda$ a power of two and $g$ a short kernel vector, the best one closes a $1/(2nK(G+1))$ fraction of the optimality gap, so polynomially many rounds reach an optimum. It is the core of the generalized $n$-fold algorithm used as Theorem 2.8.
--
--   **Formalization Note** Feasibility and objective are those of `BoundedNFold.program`; $nK$ is the number of variables.
-- source:
--   Eisenbrand–Hunkenschröder–Klein, Faster algorithms for integer programs with block structure (ICALP 2018, arXiv:1802.06289), Lemma (halving/augmentation via Graver-best steps, cf. Hemmecke–Onn–Romanchuk); black box of Theorem 2.8 of 'A Fixed-Parameter Algorithm for 4-Block Integer Programming' (STOC 2027 #350), p. 5

import Mathlib
import Definitions.hex_00.hex_49.Def_FourBlockIP350_NF_GraverBounds

namespace FourBlockIP350.NF
open FourBlockIP350.Main
open scoped BigOperators

theorem augment {K n Δ : ℕ} (I : BoundedNFold K n) (hQ : I.blocks.Bounded Δ)
    (z w : LocalCol K n → ℤ) (hz : Feasible I.program z) (hw : Feasible I.program w)
    (hlt : Objective I.program w < Objective I.program z) :
    ∃ j : ℕ, ∃ g : LocalCol K n → ℤ,
      l1 g ≤ graverBound K Δ ∧ I.blocks.matrix.mulVec g = 0 ∧
      Feasible I.program (z + ((2 : ℤ) ^ j) • g) ∧
      (∃ c, (2 : ℤ) ^ j ≤ |w c - z c|) ∧
      (2 * ((n * K : ℕ) : ℤ) * ((graverBound K Δ : ℤ) + 1)) * ((2 : ℤ) ^ j * ∑ c, I.c c * g c)
        ≤ Objective I.program w - Objective I.program z := by sorry

end FourBlockIP350.NF
