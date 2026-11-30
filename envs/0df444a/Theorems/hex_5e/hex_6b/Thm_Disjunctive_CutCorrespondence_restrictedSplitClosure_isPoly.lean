-- Prove2me | Theorems.hex_5e.hex_6b.Thm_Disjunctive_CutCorrespondence_restrictedSplitClosure_isPoly
-- name    : Disjunctive.CutCorrespondence.restrictedSplitClosure_isPoly
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-11-27T07:12:36.374886+00:00
-- url     : https://prove2.me/theorems/5e6b13ae-7e23-5132-a23a-818181b8878f
-- title:
--   The restricted split closure of a mixed 0-1 polyhedron is a polyhedron
-- statement:
--   Let $P=\{x\in\mathbb R^n:\tilde Ax\ge\tilde b\}$ be the LP relaxation of a mixed 0-1 program with 0-1 variables $N'$, where, as throughout Chapter 8 of Balas' *Disjunctive Programming*, the system contains the rows $x_j\ge0$ for all $j$ and $-x_j\ge-1$ for all $j\in N'$. For an integer vector $t\in\mathbb Z^n$ supported on $N'$, the split disjunction $t\cdot x\le -1\ \lor\ t\cdot x\ge 0$ is satisfied by every point of $P$ whose $N'$-coordinates are integral. Its split hull is
--   $$P_t=\mathrm{conv}\big(P\cap(\{t\cdot x\ge0\}\cup\{t\cdot x\le-1\})\big).$$
--
--   **Claim.** The *restricted split closure*
--   $$\mathrm{RSC}(P)=P\cap\bigcap_{t\in\mathbb Z^{N'}}P_t$$
--   is again a polyhedron: it equals $\{x:A''x\ge b''\}$ for some finite system.
--
--   This is the only remaining ingredient of Theorem 8.7(c) (rank of strengthened lift-and-project cuts). It is shown that the elementary strengthened lift-and-project closure for the disjunction on any $x_k$, $k\in N'$, intersected over all representations of $P$, equals $\mathrm{RSC}(P)$; in particular it does not depend on $k$. The statement is a split-closure polyhedrality result in the spirit of Cook–Kannan–Schrijver, restricted to splits whose boundary $t\cdot x=0$ passes through the origin. Numerical experiments in dimensions 2 and 3 always produced polyhedra. Finitely many $t$ always sufficed, but $t\in\{-1,0,1\}^{N'}$ is not always enough.
--
--   **Formalization Note.** The data are real (not necessarily rational), and the convex hull is the plain (not closed) convex hull, which is closed here because $P$ is bounded in its $N'$-coordinates.
-- source:
--   Implicit in Balas, Disjunctive Programming, Springer 2018, DOI 10.1007/978-3-030-00148-3, §8.4, pp. 104-105 (rank of strengthened L&P cuts, Theorem 8.7(c)) combined with Theorem 6.4 (strengthened cut); split-closure background: Cook, Kannan, Schrijver, Chvátal closures for mixed integer programming problems, Math. Programming 47 (1990) 155-174

import Mathlib
import Definitions.hex_5d.hex_ca.Def_Disjunctive_CutCorrespondence_Basic
import Definitions.hex_7c.hex_64.Def_Disjunctive_CutCorrespondence_Cglp_v2

namespace Disjunctive.CutCorrespondence

/-- The restricted split closure of a mixed 0-1 polyhedron `P = Poly A b` — the intersection of
`P` with `conv(P ∖ {-1 < t·x < 0})` over all integer vectors `t` supported on the 0-1 index set
`N'` — is again a polyhedron. (This is what the strengthened lift-and-project closure of
Balas, Ch. 8, reduces to: see `strengthenedLPClosure_isPoly`.) -/
theorem restrictedSplitClosure_isPoly {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (Nprime : Finset (Fin n)) (hsys : IsMixedZeroOneSystem A b Nprime) :
    ∃ (m' : ℕ) (A' : Matrix (Fin m') (Fin n) ℝ) (b' : Fin m' → ℝ),
      Poly A' b' = Poly A b ∩ ⋂ (t : Fin n → ℤ) (_ : ∀ j ∉ Nprime, t j = 0),
        convexHull ℝ (Poly A b ∩
          {x | 0 ≤ (fun j => (t j : ℝ)) ⬝ᵥ x ∨ (fun j => (t j : ℝ)) ⬝ᵥ x ≤ -1}) := by sorry

end Disjunctive.CutCorrespondence
