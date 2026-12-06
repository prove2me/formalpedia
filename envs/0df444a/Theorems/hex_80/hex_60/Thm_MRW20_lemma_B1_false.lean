-- Prove2me | Theorems.hex_80.hex_60.Thm_MRW20_lemma_B1_false
-- name    : MRW20.lemma_B1_false
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-13T22:22:53.375483+00:00
-- url     : https://prove2.me/theorems/8060ff1f-8ff1-4ce6-925a-d60dc95975d3
-- title:
--   Lemma B.1 as printed is false
-- statement:
--   The printed Lemma B.1 is false: it is not true that for every bounded,
--   connected, closed set $S\subseteq\mathbb R^2$ with $S=\overline{\operatorname{int} S}$ and every vector $v$,
--   if the interiors of $S$ and $S+v$ are disjoint then the interiors of $S$ and $S+c\,v$ are disjoint for
--   every integer $c\ne0$. (Counterexample: the closed unit squares with lower-left corners $(0,0),(1,1),(2,0)$,
--   $v=(1,0)$, $c=2$.)
--
--   *Formalization Note.* "Overlap" is read as "the interiors meet", the reading of Demaine et al. [11]
--   for shapes; "connected" is `IsConnected` (nonempty, connected); the counterexample is in fact
--   path-connected. Under plain set intersection the statement becomes Milestone 10. Errata S53.
-- source:
--   P.-É. Meunier, D. Regnault, D. Woods, The program-size complexity of self-assembled paths, STOC 2020, https://arxiv.org/abs/2002.04012, Lemma B.1 (Appendix B), interior-overlap reading. Lean source: github.com/xiangyazi24/tile at commit 6908db9385738a95b98fe98a5c1a4536b898e1aa, Tile.MRW20.Errata.lemmaB1_false (Tile/MRW20/Errata/LemmaB1.lean).

import Mathlib
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace MRW20
theorem lemma_B1_false :
    ¬ ∀ (S : Set (ℝ × ℝ)) (v : ℝ × ℝ),
      IsClosed S → Bornology.IsBounded S → IsConnected S → closure (interior S) = S →
      ¬ (interior S ∩ interior ((fun p => p + v) '' S)).Nonempty →
      ∀ c : ℤ, c ≠ 0 →
        ¬ (interior S ∩ interior ((fun p => p + (c : ℝ) • v) '' S)).Nonempty := by sorry
end MRW20
