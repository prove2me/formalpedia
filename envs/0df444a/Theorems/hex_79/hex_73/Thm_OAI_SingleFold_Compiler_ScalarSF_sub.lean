-- Prove2me | Theorems.hex_79.hex_73.Thm_OAI_SingleFold_Compiler_ScalarSF_sub
-- name    : OAI.SingleFold.Compiler.ScalarSF.sub
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-19T17:22:45.749679+00:00
-- url     : https://prove2.me/theorems/79737255-0e9b-4029-80e3-70b78c375bdb
-- title:
--   Truncated subtraction of single-fold functions is single-fold
-- statement:
--   A function $f:\mathbb{N}^\alpha\to\mathbb{N}$ is scalar-SF if its graph $\{(x,v):v=f(x)\}$ has a single-fold Diophantine representation. If $f$ and $g$ are scalar-SF, then so is
--   $$
--   x\mapsto f(x)\mathbin{\dot-}g(x)=\max\bigl(f(x)-g(x),0\bigr) .
--   $$
--
--   Truncated subtraction is needed, for instance, to compute remainders and differences of packed numbers.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/NumberTheory/SingleFold/Power.lean#L230-L244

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
import Definitions.hex_93.hex_d5.Def_OAI_NumberTheory_SingleFold_EllipticGrowth
import Definitions.hex_3c.hex_2c.Def_OAI_NumberTheory_SingleFold_Pell
import Definitions.hex_f1.hex_75.Def_OAI_NumberTheory_SingleFold_Power

open OAI OAI.SingleFold OAI.SingleFold.Compiler
variable {α : Type} {f g : (α → ℕ) → ℕ}

theorem OAI.SingleFold.Compiler.ScalarSF.sub (hf : ScalarSF f) (hg : ScalarSF g) : ScalarSF (fun z => f z-g z) := by sorry
