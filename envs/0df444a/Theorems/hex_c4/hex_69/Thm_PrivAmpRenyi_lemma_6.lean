-- Prove2me | Theorems.hex_c4.hex_69.Thm_PrivAmpRenyi_lemma_6
-- name    : PrivAmpRenyi.lemma_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:09:42.897487+00:00
-- url     : https://prove2.me/theorems/c469ab0b-a8d4-5a8a-b2f8-1f077b2b777e
-- title:
--   Lemma 6 — 2-universal families of hash functions are 1-randomizing
-- statement:
--   **Lemma 6.** Any 2-universal family of hash functions is 1-randomizing.
--
--   Explicitly: let $\mathcal H$ be any set with a probability distribution $p$, and $h\mapsto\mathrm{hash}_h:\mathcal A\to\mathcal C$ a family of hash functions with $\Pr_{h\sim p}[\mathrm{hash}_h(a)=\mathrm{hash}_h(a')]=1/|\mathcal C|$ for all $a\neq a'$ (Definition 5). Then for every finite side system $E$ and every CQ operator $\rho_{AE}=\sum_a|a\rangle\langle a|\otimes\rho_E(a)\in\mathrm L(A\otimes E)$ (with arbitrary, not necessarily positive, blocks $\rho_E(a)$),
--
--   $$
--   \mathbb E_{h\sim p}\big\|\big((\mathcal R^h-\mathcal U)\otimes\mathrm{id}_E\big)(\rho_{AE})\big\|_2\le\|\rho_{AE}\|_2 ,
--   $$
--
--   where $\mathcal R^h$ is the hash channel of $\mathrm{hash}_h$ and $\mathcal U$ the perfectly randomizing channel; this is Definition 4 (CQ case) with $\lambda=1$.
--
--   Differences from the source:
--   - encoding: a family $\mathcal H\subseteq\mathcal A\to\mathcal C$ with distribution $p$ → an arbitrary index set $\mathcal H$ with a probability mass function $p$ and an evaluation map $\mathrm{hash}:\mathcal H\to(\mathcal A\to\mathcal C)$; reason: the source family is the case of the inclusion map, and an indexed family is the same as its push-forward distribution on functions, so no instance changes
--   - encoding: the side system $E$ left implicit in Definition 4 → the conclusion quantified over every finite side system $E$; reason: "1-randomizing" in the paper is a property for the side system at hand, whatever it is; quantifying over all of them is the source's claim
--   - encoding: $\mathbb E_h\|\cdot\|_2$ → $\sum_h p(h)\|\cdot\|_2$ in $[0,\infty]$; reason: expectation of a nonnegative quantity, no summability side condition needed
-- source:
--   Dupuis, Privacy amplification and decoupling without smoothing, arXiv:2105.05342v2, Lemma 6, p. 7

import Mathlib
import Definitions.hex_15.hex_9e.Def_PrivAmpRenyi_Randomizing
import Definitions.hex_7e.hex_ae.Def_PrivAmpRenyi_TwoUniversal

open Matrix
open scoped ComplexOrder ENNReal

namespace PrivAmpRenyi

/-- **Lemma 6** (Dupuis, arXiv:2105.05342v2, Lemma 6, p. 7). Any 2-universal family of hash
functions is 1-randomizing.

For a family `hash : 𝓗 → 𝒜 → 𝒞` with distribution `p` satisfying
`Pr_{h∼p}[h(a) = h(a')] = 1/|𝒞|` for all `a ≠ a'` (Definition 5), and for every finite side
system `E`, every CQ operator `X ∈ L(A ⊗ E)` satisfies
`𝔼_h ‖((R^h − U) ⊗ id_E)(X)‖₂ ≤ ‖X‖₂` (Definition 4, CQ case, with `λ = 1`). -/
theorem lemma_6 {A C : Type} [Fintype A] [DecidableEq A] [Fintype C] [DecidableEq C]
    {H : Type*} (p : PMF H) (hash : H → A → C) (h2 : IsTwoUniversal p hash) :
    ∀ (E : Type) [Fintype E] [DecidableEq E], IsRandomizingCQ E p hash 1 := by sorry

end PrivAmpRenyi
