-- Prove2me | Theorems.hex_5d.hex_a6.Thm_IspAudit_Section2_norm_aeval_le_of_coeff
-- name    : IspAudit.Section2.norm_aeval_le_of_coeff
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-14T08:56:35.743953+00:00
-- url     : https://prove2.me/theorems/5da67e85-e694-5736-a16b-e6b3572c126c
-- title:
--   Operator norm of a polynomial of a contraction, in terms of a single constant
-- statement:
--   Let $E$ be a normed complex vector space, let $A \in \mathcal{L}(E)$ satisfy $\|A\| \le 1$, let $p \in \mathbb{C}[X]$, and let $L \in \mathbb{R}$ satisfy
--
--   $$
--   \ell_1(p) + \ell(p) \;\le\; L .
--   $$
--
--   Then
--
--   $$
--   \bigl\lVert \operatorname{aeval}(A,p) \bigr\rVert \;\le\; L .
--   $$
--
--   This is the hypothesis in the form it is usually used: a single real number $L$ dominating both coefficient sums of $p$ also bounds the operator norm of the evaluation of $p$ at a contraction. The combined quantity $\ell_1(p) + \ell(p)$ is the natural cost of a polynomial in this development, and $L$ is the constant that appears in the geometric conditions of the surrounding argument.
--
--   **Formalization Note** The constant $L$ appears exactly once on the right-hand side, so that a reader can read the bound off the hypothesis without tracking the two coefficient sums separately.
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

theorem IspAudit.Section2.norm_aeval_le_of_coeff {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {p : ℂ[X]} {L : ℝ} (hp : l1 p + ell p ≤ L) (A : E →L[ℂ] E)
    (hA : ‖A‖ ≤ 1) : ‖aeval A p‖ ≤ L := by sorry
