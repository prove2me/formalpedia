-- Prove2me | Theorems.hex_69.hex_57.Thm_OAI_NumberTheory_EffectiveVojta_Solvers_solve_correct
-- name    : OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-14T22:14:26.429345+00:00
-- url     : https://prove2.me/theorems/69578efc-73ff-5df1-93cb-3d81d28d0a4c
-- title:
--   Theorem A — computing the exceptional set and the constant in the truncated Vojta inequality
-- statement:
--   OpenAI, p. 2: “**Theorem A** (Effective truncated Vojta inequality). *Let $X$ be smooth, proper and integral over a number field $K$. Let $D$ be a reduced divisor with geometric normal crossings, possibly empty, and $A$ a big line bundle. Given these data, $S$ and the model as above, the height presentations below, an integer $r \ge 1$ and a rational $\varepsilon > 0$, one can compute a proper closed $K$-subset $Z \subset X$ containing $D$ and a positive integer $C$ such that $h_{K_X+D}(x) \le d(F) + N_S^{(1)}(D,x) + \varepsilon h_A(x) + C$ (1.1) for every $x \in (X \setminus Z)(\overline K)$ with $F = K(x)$ and $[F:K] \le r$.*”
--
--   The statement says that one partial recursive function $f$ exists, from codes to pairs of a cut and an integer, such that the following holds for every input code $u$, every problem $P$ (`Problem` of the bundle: a number field $K$, a smooth proper integral $X$ over it, a divisor with étale-local normal crossings, a big line bundle, a projective modification, patches, height presentations, a contact datum for the support of $D$, a degree bound $b \ge 1$ and a rational $\varepsilon > 0$) and every element $\alpha$ of $K$: if $u$ encodes $(P, \alpha)$ (`Problem.Encoded`), then $f$ is defined at $u$ and returns some $(e, C)$ with $C > 0$ which solves $(P, \alpha)$ (`Problem.Solved`). To solve means that $e$ names one of the patches of $P$, that the set $Z$, the complement of the intersection of that patch with the interior of the locus where the polynomial of $e$ is a unit (so $Z$ contains the complement of the patch), is closed and not all of $X$, and that for every algebraic point of $X$ outside $Z$ and outside the support of $D$ and every field of definition $F$ of degree at most $b$ over $K$, the point lifts uniquely to the modification $Y$ and the height of the presented log canonical bundle at the lift is at most the truncated count plus $d(F)$ plus $\varepsilon$ times the height of the big bundle plus $C$. The bundle gives the codes and the heights in full.
--
--   The function is chosen before $u$, $P$ and $\alpha$; a single code $u$ may encode several pairs $(P, \alpha)$, and then one value $(e, C)$ must solve all of them.
--
--   **Formalization note.** The paper's output is a proper closed set $Z$ *containing $D$*. The Lean cut does not have to contain the support of $D$: the inequality is asserted for the algebraic points outside both $Z$ and the support of $D$. Because $X$ is integral and $D \ne X$, the union of $Z$ and the support of $D$ is again proper and closed, so the points the statement speaks of are exactly the points outside a proper closed set containing $D$; the cut is the paper's $Z$ before $D$ is added. (The paper's $D$ is a divisor on the integral scheme $X$, so $D \ne X$.) The cut is patch-based: $Z$ contains the complement of the chosen patch (it is the complement of the patch intersected with the interior of the unit locus of the cut's polynomial), and the statement also requires that every point outside $Z$ and outside the support of $D$ lifts uniquely to $Y$, which holds on a patch where $Y \to X$ is an isomorphism. The last sentence of Theorem A, “If $\dim X > 0$, one may prescribe any integer in place of $C$, allowing $Z$ to change”, is not part of this statement; it is the milestone [`prescribed_correct`](https://prove2.me/theorems/e19a85d3-6483-5675-b8c5-d301559c860a). “Computable” is read as partial recursive on explicit codes of the data, and the exceptional set is given as a patch together with a polynomial, which is what lets a function return it; the paper itself says that “the algorithm may include the complement of the chart in $Z$”.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri–Lang, OpenAI Math Release preprint, December 11, 2026, https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf, p. 2, Theorem A; Lean statement: OpenAI comparator challenge https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/ComparatorChallenges/EffectiveVojta.lean (result family 383), Apache License 2.0

import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexCohomology
import Mathlib.Computability.Partrec
import Std.Tactic.BVDecide.LRAT.Internal.Formula.RupAddResult
import Definitions.hex_a8.hex_3e.Def_VojtaEffective

open CategoryTheory

namespace OAI.NumberTheory.EffectiveVojta.Solvers

attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver

set_option synthInstance.maxSize 1000

theorem solve_correct :
  ∃ f : Input →. Cut × ℤ, Partrec f ∧
    ∀ u (P : Problem) (α : P.K), P.Encoded α u →
      ∃ e C, (e, C) ∈ f u ∧ 0 < C ∧ P.Solved α e C := by
  sorry

end OAI.NumberTheory.EffectiveVojta.Solvers
