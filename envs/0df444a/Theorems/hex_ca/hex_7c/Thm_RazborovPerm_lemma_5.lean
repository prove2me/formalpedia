-- Prove2me | Theorems.hex_ca.hex_7c.Thm_RazborovPerm_lemma_5
-- name    : RazborovPerm.lemma_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:38:53.120024+00:00
-- url     : https://prove2.me/theorems/ca7ca80f-7f99-50f0-980a-b2f9b32ab3c4
-- title:
--   Lemma 5 — the edge events of a forest under $E_-$ are independent, each with probability $1/2$
-- statement:
--   Let $E\in B_n$ be a forest, $E=\{e_{i_1j_1},\dots,e_{i_pj_p}\}$. Then the events $\{e_{i_kj_k}\in E_-\}$ ($1\le k\le p$) are mutually independent: for every $K\subseteq E$, $\mathbf P[K\subseteq E_-]=\prod_{e\in K}\mathbf P[e\in E_-]$; and each has probability $1/2$.
--
--   Differences from the source:
--   - encoding: the events {e ∈ E₋} (e ∈ E) are independent → for every K ⊆ E, P[K ⊆ E₋] = ∏_{e∈K} P[e ∈ E₋] (mutual independence), with probabilities as counting ratios over h ∈ {0,1}^{V∪W}; reason: the definition of mutual independence of a finite family of events
-- source:
--   Razborov, Math. Notes 37 (1985), Lemma 5, p. 490

import Mathlib
import Definitions.hex_7e.hex_9c.Def_RazborovPerm_Random

set_option autoImplicit false

namespace RazborovPerm

/-- Lemma 5 (Razborov, Math. Notes 37 (1985), p. 490). Let `E ∈ Bₙ` be a forest. Then the events
`{e ∈ E₋}` (`e ∈ E`) are (mutually) independent, each with probability `1/2`: for every
`K ⊆ E`, `P[∀ e ∈ K, e ∈ E₋] = ∏_{e ∈ K} P[e ∈ E₋]`, and `P[e ∈ E₋] = 1/2` for every `e ∈ E`. -/
theorem lemma_5 (m : ℕ) (E : Finset (Fin m × Fin m)) (hE : IsForest E) :
    (∀ K ⊆ E, probMinus m {G | K ⊆ G} = ∏ e ∈ K, probMinus m {G | e ∈ G}) ∧
      (∀ e ∈ E, probMinus m {G | e ∈ G} = 1 / 2) := by sorry

end RazborovPerm
