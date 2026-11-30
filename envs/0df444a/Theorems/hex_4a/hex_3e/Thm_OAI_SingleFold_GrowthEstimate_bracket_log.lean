-- Prove2me | Theorems.hex_4a.hex_3e.Thm_OAI_SingleFold_GrowthEstimate_bracket_log
-- name    : OAI.SingleFold.GrowthEstimate.bracket_log
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-19T17:09:04.848389+00:00
-- url     : https://prove2.me/theorems/4a3e441e-9446-4d8f-a4ba-e6d565407062
-- title:
--   Logarithmic size of the bracketed value
-- statement:
--   Let $W:\mathbb{N}\to\mathbb{N}$ with $W(j)>0$, and $a,c\in\mathbb{R}$ with $|\log W(j)-aj^2|\le c$ for all $j\ge1$. Assume $a>0$, $k\ge1$ and $W(k)\le u+W(1)<W(k+1)$. Then
--   $$
--   ak^2-c\le\log\bigl(u+W(1)\bigr)<4ak^2+c .
--   $$
--
--   So the bracket index $k$ of $u$ satisfies $ak^2\asymp\log u$. This relates the input size to the index.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/NumberTheory/SingleFold/HeightGrowth.lean#L66-L82

import Mathlib
import Definitions.hex_5c.hex_db.Def_SingleFold
import Definitions.hex_67.hex_10.Def_OAI_NumberTheory_SingleFold_PolynomialCompiler
import Definitions.hex_2e.hex_ce.Def_OAI_NumberTheory_SingleFold_RationalCodes
import Definitions.hex_7a.hex_75.Def_OAI_NumberTheory_SingleFold_EllipticCoordinates
import Definitions.hex_9b.hex_3c.Def_OAI_NumberTheory_SingleFold_FunctionalCompiler
import Definitions.hex_ff.hex_f3.Def_OAI_NumberTheory_SingleFold_DescentMap
import Definitions.hex_1c.hex_92.Def_OAI_NumberTheory_SingleFold_SquareSupport
import Definitions.hex_3c.hex_a8.Def_OAI_NumberTheory_SingleFold_LocalDescent
import Definitions.hex_24.hex_2d.Def_OAI_NumberTheory_SingleFold_EllipticHeight
import Definitions.hex_bd.hex_5a.Def_OAI_NumberTheory_SingleFold_QuadraticHeight
import Definitions.hex_4f.hex_47.Def_OAI_NumberTheory_SingleFold_FiniteGeneration
import Definitions.hex_b6.hex_d8.Def_OAI_NumberTheory_SingleFold_Rank
import Definitions.hex_94.hex_62.Def_OAI_NumberTheory_SingleFold_Duplication
import Definitions.hex_2f.hex_81.Def_OAI_NumberTheory_SingleFold_Torsion

open OAI OAI.SingleFold
open Filter
open scoped Topology
variable {W : ℕ → ℕ} {a c : ℝ}

theorem OAI.SingleFold.GrowthEstimate.bracket_log {u k : ℕ} (hW : ∀ j, 0<W j) (ha : 0<a)
    (happrox : ∀ j, 1≤j → |Real.log (W j:ℝ)-a*(j:ℝ)^2|≤c)
    (hk : 1≤k) (hb : W k≤u+W 1 ∧ u+W 1<W (k+1)) :
      a*(k:ℝ)^2-c ≤ Real.log (u+W 1:ℕ) ∧
      Real.log (u+W 1:ℕ) < 4*a*(k:ℝ)^2+c := by sorry
