-- Prove2me | Theorems.hex_d9.hex_43.Thm_CountingLinExt33_order_ideal_recurrence
-- name    : CountingLinExt33.order_ideal_recurrence
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T03:14:56.17135+00:00
-- url     : https://prove2.me/theorems/d9432023-cbf0-52c3-a1a8-93e1f29a6789
-- title:
--   §3.1 — the order-ideal recurrence computes $e(P)$
-- statement:
--   Let $P$ be a finite poset on $V$ and let $F$ be a function on subsets of $V$ with
--   $$F(\varnothing)=1,\qquad F(I)=\sum_{v\in\max_P(I)}F(I\setminus\{v\})\quad\text{for every nonempty ideal } I\in\mathcal I(P).$$
--   Then $F(I)=e(P[I])$ for every ideal $I$, and in particular $F(V)=e(P)$.
--
--   **Formalization Note** $e(P[I])$ is `inducedExtensionCount`; the last claim identifies it at $I=V$ with the published `extensionCount`.
-- source:
--   Keigo Oka, Counting Linear Extensions Faster than 2^n, STOC 2027 submission #725 (manuscript dated October 26, 2026; sha256 39412ca8…f151825), §3.1, p. 2 (the recurrence for $F$)

import Mathlib
import Definitions.hex_1a.hex_5f.Def_FCP_LinearExtensions
import Definitions.hex_a3.hex_b8.Def_CountingLinExt33_Main_Orders
import Definitions.hex_fc.hex_c5.Def_CountingLinExt33_Combinatorics

open CountingLinExt33.Main

namespace CountingLinExt33

theorem order_ideal_recurrence (n : ℕ) (P : PartialOrder (Fin n))
    (F : Finset (Fin n) → ℕ) (h0 : F ∅ = 1)
    (hrec : ∀ I : Finset (Fin n), IdealOn P Finset.univ I → I.Nonempty →
      F I = ∑ v ∈ maxElems P I, F (I.erase v)) :
    (∀ I : Finset (Fin n), IdealOn P Finset.univ I → F I = inducedExtensionCount P I) ∧
    F Finset.univ = extensionCount P := by sorry

end CountingLinExt33
