-- Prove2me | Theorems.hex_8a.hex_22.Thm_IspAudit_Section2_norm_aeval_sub_le_of_coeff
-- name    : IspAudit.Section2.norm_aeval_sub_le_of_coeff
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-14T08:56:36.424958+00:00
-- url     : https://prove2.me/theorems/8a22535d-50e6-5927-8558-5d213c31eb19
-- title:
--   Lipschitz constant of polynomial evaluation, in terms of a single constant
-- statement:
--   Let $E$ be a normed complex vector space, let $A, B \in \mathcal{L}(E)$ satisfy $\|A\| \le 1$ and $\|B\| \le 1$, let $p \in \mathbb{C}[X]$, and let $L \in \mathbb{R}$ satisfy
--
--   $$
--   \ell_1(p) + \ell(p) \;\le\; L .
--   $$
--
--   Then
--
--   $$
--   \bigl\lVert \operatorname{aeval}(A,p) - \operatorname{aeval}(B,p) \bigr\rVert
--   \;\le\; L \, \bigl\lVert A - B \bigr\rVert .
--   $$
--
--   Together with the preceding proposition this says that the evaluation of a polynomial is Lipschitz in the operator, with a constant equal to the combined coefficient cost of the polynomial. A geometric condition of the surrounding construction phrased in terms of this Lipschitz constant therefore depends on the polynomial only through $\ell_1(p) + \ell(p)$.
--
--   **Formalization Note** The constant is the same $L$ as in the hypothesis, so the Lipschitz constant of the evaluation can be read directly from the hypothesis.
-- source:
--   anthropics/formal-math, Minimal/Blocks.lean, commit 6bb031d7ecd6f25331359cd20e5d4333f389da9b (Apache-2.0), transcribed verbatim; audit bundle: https://doi.org/10.5281/zenodo.25176953

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Algebra.Group.Embedding
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_0e.hex_9c.Def_IspAudit_Section2_l1
import Definitions.hex_c5.hex_15.Def_IspAudit_Section2_ell
open Polynomial Module
open scoped InnerProductSpace
open IspAudit.Section2 (l1 ell)

theorem IspAudit.Section2.norm_aeval_sub_le_of_coeff {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {p : ℂ[X]} {L : ℝ} (hp : l1 p + ell p ≤ L) (A B : E →L[ℂ] E)
    (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) : ‖aeval A p - aeval B p‖ ≤ L * ‖A - B‖ := by sorry
