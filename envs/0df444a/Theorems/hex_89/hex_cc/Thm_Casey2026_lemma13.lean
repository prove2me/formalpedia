-- Prove2me | Theorems.hex_89.hex_cc.Thm_Casey2026_lemma13
-- name    : Casey2026.lemma13
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T19:53:27.317101+00:00
-- url     : https://prove2.me/theorems/89cc5513-ebab-5bfc-b9f6-9523b87036d5
-- title:
--   Lemma 13: an FJR-deviating group contains an EJR+-heavy candidate
-- statement:
--   If $\ell\ge1$ and $(S,T)$ is FJR-deviating at level $\ell$ for $W$, some $c\in T$ has $|S_\ell\cap N_c|/\ell\ge n/k$.
-- source:
--   M. M. Casey, Two Paths to Core+, arXiv:2612.06283v1 (2026), Lemma 13

import Definitions.hex_5b.hex_7d.Def_Casey2026_Defs
import Mathlib

namespace Casey2026

theorem lemma13 {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C] (E : Election V C) {W : Finset C} {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {S : Finset V}
    {T : Finset C} (h : IsFJRDeviating E W ℓ S T) :
    ∃ c ∈ T, quota E ≤ ((approversIn E (levelSet E W ℓ) c).card : ℚ) / ℓ := by sorry

end Casey2026
