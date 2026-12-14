-- Prove2me | Theorems.hex_cf.hex_4f.Thm_IspAudit_Section2_norm_aeval_sub_le
-- name    : IspAudit.Section2.norm_aeval_sub_le
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-14T08:56:36.56395+00:00
-- url     : https://prove2.me/theorems/cf4f6329-6f78-570d-a2c3-29cf46f9b227
-- title:
--   Lipschitz continuity of polynomial evaluation in the operator
-- statement:
--   Let $E$ be a normed complex vector space, let $A, B \in \mathcal{L}(E)$ satisfy $\|A\| \le 1$ and $\|B\| \le 1$, and let $p \in \mathbb{C}[X]$. Then
--
--   $$
--   \bigl\lVert \operatorname{aeval}(A,p) - \operatorname{aeval}(B,p) \bigr\rVert
--   \;\le\; \ell(p) \, \bigl\lVert A - B \bigr\rVert .
--   $$
--
--   Two contractions that are close in operator norm have their polynomial evaluations close in operator norm, at a rate controlled by the degree-weighted coefficient sum $\ell(p)$. This turns a quantitative hypothesis about two operators into a quantitative hypothesis about the polynomials applied to them.
--
--   **Formalization Note** The right-hand side is the degree-weighted sum of the coefficients of $p$ times the operator-norm distance between the two operators.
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
import Definitions.hex_c5.hex_15.Def_IspAudit_Section2_ell
open Polynomial Module
open scoped InnerProductSpace
open IspAudit.Section2 (ell)

theorem IspAudit.Section2.norm_aeval_sub_le {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (A B : E →L[ℂ] E) (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) (p : ℂ[X]) :
    ‖aeval A p - aeval B p‖ ≤ ell p * ‖A - B‖ := by sorry
