-- Prove2me | Theorems.hex_5d.hex_ab.Thm_OAI_SingleFold_DuplicationBound_small_points
-- name    : OAI.SingleFold.DuplicationBound.small_points
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-19T17:03:31.795155+00:00
-- url     : https://prove2.me/theorems/5dab9991-5fab-4b0e-a36c-500424a5167b
-- title:
--   Rational points of $y^2=x^3-25x$ with $x$ of small height
-- statement:
--   For a rational $x$ let $h(x)=\max(|\mathrm{num}(x)|,\mathrm{den}(x))$ in lowest terms, and let $\mathrm{dup}(x)=\dfrac{(x^2+25)^2}{4x(x^2-25)}$ be the $x$-coordinate of $2P$ on $y^2=x^3-25x$ when $x(P)=x$. If $y^2=x^3-25x$ with $x,y\in\mathbb{Q}$ and $h(x)<185$, then
--   $$
--   x\in\Bigl\{0,\ 5,\ -5,\ -4,\ 45,\ \tfrac{25}{4},\ -\tfrac59\Bigr\} .
--   $$
--
--   This finite list covers the base cases of the height-growth argument. It is obtained by a finite search.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/NumberTheory/SingleFold/Duplication.lean#L130-L164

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

open OAI OAI.SingleFold OAI.SingleFold.DuplicationBound

theorem OAI.SingleFold.DuplicationBound.small_points {x y : ℚ} (he : y^2=x^3-25*x) (hH : height x < 185) :
    x=0 ∨ x=5 ∨ x= -5 ∨ x= -4 ∨ x=45 ∨ x=25/4 ∨ x= -5/9 := by sorry
