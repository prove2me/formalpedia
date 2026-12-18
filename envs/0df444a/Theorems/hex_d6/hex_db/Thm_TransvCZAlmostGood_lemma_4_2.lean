-- Prove2me | Theorems.hex_d6.hex_db.Thm_TransvCZAlmostGood_lemma_4_2
-- name    : TransvCZAlmostGood.lemma_4_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:30:20.106959+00:00
-- url     : https://prove2.me/theorems/d6dbd736-f513-529c-b10f-9bf8ab48b884
-- title:
--   Lemma 4.2 — 2D point-interpolating codewords on ϵ-closed sets (corrected: roundings and nonzero-at-point)
-- statement:
--   Let $\mathbb F_q$ be a finite field of characteristic $2$ with $q>2^{n^2}$ and $m\ge0$. There exist evaluation sets $\{y_b\},\{z_c\}$ (distinct points) such that for every $\epsilon$ satisfying
--   $$(\lceil\epsilon n\rceil-1)+\lceil\sqrt{2\epsilon}\,n\rceil+\lceil\epsilon n\rceil\le m-1,\tag{4.21}$$
--   every $\epsilon$-closed $M\subseteq[n]^2$ and every $(b,c)\in M'=M\setminus L(M)$, there is a polynomial of degree at most $m-1$ in each variable whose evaluation is nonzero at $(b,c)$ and vanishes on
--   $$(M'\setminus\{(b,c)\})\cup L(M)=M\setminus\{(b,c)\}.$$
--
--   These codewords let the data on the sparse points of $M$ be adjusted independently (Corollary 4.3).
--
--   Differences from the source:
--   - correction: (4.21)/(4.49) in real numbers, "roundings omitted" (p. 19, 22) → ϵn, √(2ϵ)n, (6ϵ)^{1/3}n replaced by their ceilings (Cond421, Cond449); reason: p. 19: "we should take the smallest integers greater than each of these numbers, but this slight difference is omitted"; the proof uses the integer quantities ⌈ϵn⌉-1 ≥ Δ(M'), D_2 ≤ ⌈√(2ϵ)n⌉; excluded: the ϵ for which only the unrounded inequality holds
--   - correction: "there is a polynomial whose evaluation vanishes" on M ∖ {p} → a polynomial of degree ≤ m-1 in each variable (a tensor RS codeword) whose evaluation vanishes on M ∖ {p} and is nonzero at p; reason: literally satisfied by the zero polynomial; the proof ((4.22)–(4.24), p. 20; (4.58)–(4.59) and item 1, p. 23–24) and every later use need these two properties; excluded: nothing of the intended statement
--   - encoding: evaluation sets {y_b}, {z_c} and the codes C_2 ⊗ C_3 → x 0 = y, x 1 = z (injective maps Fin n → F) and grid points Fin 2 → Fin n; reason: index shift only (Corollary 4.3 calls the same codes C_1, C_2)
-- source:
--   Li, Li, Liu, arXiv:2604.01874v2, Lemma 4.2, eq. (4.21), p. 19

import Mathlib
import Definitions.hex_d0.hex_06.Def_TransvCZAlmostGood_RSGrid

namespace TransvCZAlmostGood

/-- Lemma 4.2 (corrected: roundings in (4.21) restored; the polynomial is a tensor RS codeword, i.e.
of degree at most `m - 1` in each variable, nonzero at the chosen point). -/
theorem lemma_4_2 {F : Type} [Field F] [Fintype F] [CharP F 2] (n m : ℕ)
    (hq : 2 ^ (n ^ 2) < Fintype.card F) :
    ∃ x : Fin 2 → Fin n → F, (∀ j, Function.Injective (x j)) ∧ Lemma42Prop x m := by sorry

end TransvCZAlmostGood
