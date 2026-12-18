-- Prove2me | Theorems.hex_8f.hex_e7.Thm_TransvCZAlmostGood_lemma_4_5
-- name    : TransvCZAlmostGood.lemma_4_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:30:21.670821+00:00
-- url     : https://prove2.me/theorems/8fe75c9d-3ec5-5503-944a-260b8a7152c5
-- title:
--   Lemma 4.5 — 3D point-interpolating codewords on ϵ-closed sets (corrected: roundings and nonzero-at-point)
-- statement:
--   Let $\mathbb F_q$ be a finite field of characteristic $2$ with $q>2^{3n^3}$ and $m\ge0$. There exist evaluation sets $\{x_a\},\{y_b\},\{z_c\}$ (distinct points) such that for every $\epsilon$ satisfying
--   $$2\big(\lceil\epsilon n\rceil+\lceil\sqrt{2\epsilon}\,n\rceil\big)+\lceil(6\epsilon)^{1/3}n\rceil+2\big[(\lceil\epsilon n\rceil-1)+\lceil\sqrt{2\epsilon}\,n\rceil+\lceil\epsilon n\rceil\big]\le m-1,\tag{4.49}$$
--   every $\epsilon$-closed $M\subseteq[n]^3$ and every $(a,b,c)\in M'$, there is a polynomial of degree at most $m-1$ in each variable whose evaluation is nonzero at $(a,b,c)$ and vanishes on all other points of $M$, including the full lines.
--
--   Differences from the source:
--   - correction: (4.21)/(4.49) in real numbers, "roundings omitted" (p. 19, 22) → ϵn, √(2ϵ)n, (6ϵ)^{1/3}n replaced by their ceilings (Cond421, Cond449); reason: p. 19: "we should take the smallest integers greater than each of these numbers, but this slight difference is omitted"; the proof uses the integer quantities ⌈ϵn⌉-1 ≥ Δ(M'), D_2 ≤ ⌈√(2ϵ)n⌉; excluded: the ϵ for which only the unrounded inequality holds
--   - correction: "there is a polynomial whose evaluation vanishes" on M ∖ {p} → a polynomial of degree ≤ m-1 in each variable (a tensor RS codeword) whose evaluation vanishes on M ∖ {p} and is nonzero at p; reason: literally satisfied by the zero polynomial; the proof ((4.22)–(4.24), p. 20; (4.58)–(4.59) and item 1, p. 23–24) and every later use need these two properties; excluded: nothing of the intended statement
-- source:
--   Li, Li, Liu, arXiv:2604.01874v2, Lemma 4.5, eq. (4.49), p. 22

import Mathlib
import Definitions.hex_d0.hex_06.Def_TransvCZAlmostGood_RSGrid

namespace TransvCZAlmostGood

/-- Lemma 4.5 (corrected: roundings in (4.49) restored; the polynomial is a tensor RS codeword, i.e.
of degree at most `m - 1` in each variable, nonzero at the chosen point). -/
theorem lemma_4_5 {F : Type} [Field F] [Fintype F] [CharP F 2] (n m : ℕ)
    (hq : 2 ^ (3 * n ^ 3) < Fintype.card F) :
    ∃ x : Fin 3 → Fin n → F, (∀ j, Function.Injective (x j)) ∧ Lemma45Prop x m := by sorry

end TransvCZAlmostGood
