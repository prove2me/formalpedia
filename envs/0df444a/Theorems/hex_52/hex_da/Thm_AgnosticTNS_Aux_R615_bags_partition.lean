-- Prove2me | Theorems.hex_52.hex_da.Thm_AgnosticTNS_Aux_R615_bags_partition
-- name    : AgnosticTNS.Aux.R615.bags_partition
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T17:02:00.98902+00:00
-- url     : https://prove2.me/theorems/52dad7db-421b-5a52-aa05-70d9832648ff
-- title:
--   After removing empty bags, $m=|V(\hat T)|\le n$ (Remark 6.15)
-- statement:
--   This is the vertex count in Remark 6.15 of Caro–McHugh–Strelchuk (using the TTN representation in tomography).
--
--   Let $(\mathcal T,\mathcal X)$ be a tree-cut decomposition of a graph on $[n]$, and let $(\hat T,\hat{\mathcal X})$, with $\hat T$ a tree on $m$ vertices and bags $\hat X_t$ ($t\in V(\hat T)$), be obtained from it by removing empty bags as in Lemma 6.13 (Algorithm 4, lines 4–9). Then the bags $\hat X_t$ partition $[n]$, so that
--   $$
--   \sum_{t\in V(\hat T)}|\hat X_t|=n\qquad\text{and}\qquad m=|V(\hat T)|\le n .
--   $$
--
--   Thus the TTN produced by Theorem 6.14 has at most $n$ grouped physical subsystems; after padding each to dimension $d^k$ (bags have at most $k$ vertices), this is the TTN fed to the realisable learner in Theorem 6.18.
--
--   **Formalization Note** Empty-bag removal is the platform predicate `AgnosticTNS.Supplement.IsEmptyBagRemoval` (nonempty, pairwise disjoint, covering bags on a tree, each equal to an original bag).
-- source:
--   Caro–McHugh–Strelchuk, Efficient Agnostic Learning of Tensor Network States (STOC 2027 submission #1106), Remark 6.15 (Using the representation in tomography), p.57; Lemma 6.13, p.55

import Mathlib
import Definitions.hex_45.hex_df.Def_AgnosticTNS_Supplement_IsEmptyBagRemoval
open AgnosticTNS AgnosticTNS.Supplement

namespace AgnosticTNS.Aux.R615

theorem bags_partition {n m : ℕ} (D : TreeCutDecomp n) (That : SimpleGraph (Fin m))
    (Xhat : Fin m → Finset (Fin n)) (h : IsEmptyBagRemoval D That Xhat) :
    ∑ t, (Xhat t).card = n ∧ m ≤ n := by sorry

end AgnosticTNS.Aux.R615
