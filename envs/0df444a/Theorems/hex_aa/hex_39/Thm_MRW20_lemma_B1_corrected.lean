-- Prove2me | Theorems.hex_aa.hex_39.Thm_MRW20_lemma_B1_corrected
-- name    : MRW20.lemma_B1_corrected
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-13T22:22:40.829175+00:00
-- url     : https://prove2.me/theorems/aa393753-c5c7-4d9a-9e3f-afd74dfcfeac
-- title:
--   Lemma B.1 corrected: Hopf's translate theorem in the plane
-- statement:
--   Let $S\subseteq\mathbb R^2$ be compact and connected (in particular
--   nonempty), and let $v\in\mathbb R^2$. If $S$ is disjoint from its translate $S+v$, then
--   $$S\cap(S+c\,v)=\varnothing\qquad\text{for every integer } c\ne 0.$$
--
--   This is Hopf's translate theorem (Hopf 1936/37, Satz I; Rolfsen, *Knots and Links*, §2B, Thm. 12),
--   the correct form of the paper's Lemma B.1. The paper uses Lemma B.1 to prevent the repeated blocks of a
--   pumping from colliding. For translates of a lattice path this is the statement
--   that a pumping whose first two blocks do not touch never self-intersects.
--
--   *Formalization Note.* As printed, Lemma B.1 reads "overlap" as *interiors meet*. In that reading it is
--   false: three closed unit squares at $(0,0),(1,1),(2,0)$ form a bounded, connected, regular closed set
--   whose interior misses that of its translate by $(1,0)$ but meets that of its translate by $(2,0)$
--   (errata S53; the source also proves `Tile.MRW20.Errata.lemmaB1_false`). The corrected statement uses
--   plain disjointness of the closed sets, which is Hopf's theorem; regular closedness is then
--   unnecessary. The theorem is not on the Theorem 1.1 path (Case A of Lemma 3.1 avoids it: S26,
--   S27, S53). The proof uses the vendored Jordan-curve development of Á. Begué (`schoenflies-lean`,
--   Apache-2.0); the attribution belongs in this note and in the definition metadata.
--
--   (The polyomino specialisation `lemmaB1_corrected_polyomino` is a one-line corollary; no separate node.)
-- source:
--   P.-É. Meunier, D. Regnault, D. Woods, The program-size complexity of self-assembled paths, STOC 2020, https://arxiv.org/abs/2002.04012, Lemma B.1 (Appendix B), corrected; H. Hopf, Comment. Math. Helv. 9 (1936/37) 303-319, Satz I, https://doi.org/10.1007/BF01258195. Lean source: github.com/xiangyazi24/tile at commit 6908db9385738a95b98fe98a5c1a4536b898e1aa, Tile.MRW20.Errata.lemmaB1_corrected (Tile/MRW20/Errata/LemmaB1.lean).

import Mathlib
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace MRW20
theorem lemma_B1_corrected (S : Set (ℝ × ℝ)) (v : ℝ × ℝ) (hSc : IsCompact S)
    (hS : IsConnected S) (hdis : Disjoint S ((fun p => p + v) '' S)) :
    ∀ c : ℤ, c ≠ 0 → Disjoint S ((fun p => p + c • v) '' S) := by sorry
end MRW20
