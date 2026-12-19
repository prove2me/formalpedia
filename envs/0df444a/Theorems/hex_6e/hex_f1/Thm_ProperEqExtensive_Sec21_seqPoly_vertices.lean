-- Prove2me | Theorems.hex_6e.hex_f1.Thm_ProperEqExtensive_Sec21_seqPoly_vertices
-- name    : ProperEqExtensive.Sec21.seqPoly_vertices
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T22:35:20.709794+00:00
-- url     : https://prove2.me/theorems/6ef14923-1d08-5b00-88c4-738c7b43d3d7
-- title:
--   Vertices of the sequence-form polytope are the pure strategies
-- statement:
--   The vertices of the sequence-form polytope are exactly the pure sequence-form strategies.
--
--   For a tree-form decision problem, let $X\subset\mathbb R^{\Sigma}$ be its sequence-form polytope (Section 2.1 of the source) and $S=X\cap\{0,1\}^{\Sigma}$ its set of pure strategies. Then the set of extreme points of $X$ is
--
--   $$
--   \operatorname{ext}X=S.
--   $$
--
--   Section 2.1 of the source treats a polytope game as a concise representation of the normal-form game "in which each player's set of pure strategies $S_i$ is the set of vertices of $X_i$". For extensive-form games this vertex set must coincide with the pure sequence-form strategies used in Section 4, and this theorem states that the two agree.
--
--   **Formalization Note** $X$ is `TFDP.seqPoly`, $S$ is `TFDP.pure`, and extreme points are Mathlib's `Set.extremePoints ℝ`.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Section 2.1, p. 5 (PDF p. 7): 'a polytope game represents the normal-form game in which each player's set of pure strategies S_i is the set of vertices of X_i'; Section 4, p. 9: S ⊂ {0,1}^Σ, X = conv S.

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

namespace ProperEqExtensive.Sec21

open ProperEqExtensive

theorem seqPoly_vertices (T : TFDP) :
    Set.extremePoints ℝ T.seqPoly = (↑T.pure : Set (Fin T.m → ℝ)) := by sorry

end ProperEqExtensive.Sec21
