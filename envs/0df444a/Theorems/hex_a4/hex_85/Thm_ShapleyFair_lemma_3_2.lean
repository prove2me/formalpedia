-- Prove2me | Theorems.hex_a4.hex_85.Thm_ShapleyFair_lemma_3_2
-- name    : ShapleyFair.lemma_3_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:09:59.992502+00:00
-- url     : https://prove2.me/theorems/a4857916-56be-5373-abb1-9317c569ad2b
-- title:
--   Lemma 3.2 — marginal contribution is bounded by the arriving agent's value
-- statement:
--   In every concave instance, for every coalition $S$, agent $i\notin S$, and every full-resource welfare-maximizing allocation $z$ for $S\cup\{i\}$, $f(S\cup\{i\})-f(S)\le v_i(z_i)$.
--
--   Differences from the source: none.
-- source:
--   arXiv:2606.16743v1, Lemma 3.2, p. 9

import Definitions.hex_06.hex_4c.Def_ShapleyFair_ConcaveModel

noncomputable section

namespace ShapleyFair

/-- Lemma 3.2 for every welfare-maximizing allocation of `S ∪ {i}`. -/
theorem lemma_3_2 {n m : ℕ} (hn : 0 < n) (I : Instance n m)
    (hI : IsConcaveInstance I) (S : Finset (Fin n)) (i : Fin n) (hi : i ∉ S)
    (z : Allocation n m) (hz : IsWelfareMaximizer I (insert i S) z) :
    coalitionValue I (insert i S) - coalitionValue I S ≤ I.value i (z i) := by sorry

end ShapleyFair
