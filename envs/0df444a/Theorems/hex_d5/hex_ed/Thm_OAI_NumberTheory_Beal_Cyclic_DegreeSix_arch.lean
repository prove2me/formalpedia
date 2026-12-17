-- Prove2me | Theorems.hex_d5.hex_ed.Thm_OAI_NumberTheory_Beal_Cyclic_DegreeSix_arch
-- name    : OAI.NumberTheory.Beal.Cyclic.DegreeSix.arch
-- status  : Proved
-- author  : @Tariolle
-- created : 2026-12-17T00:57:55.872292+00:00
-- url     : https://prove2.me/theorems/d5eddf81-1d42-56a1-9419-61fae8e1b73f
-- title:
--   Archimedean estimate for the hexagonal shape
-- statement:
--   Let $(A,J,C)$ be a primitive sum, let $X,Y$ be integers with $|X|=A$, $|Y|=J$ and $Y-X=C$, and let $x,y\in\mathbb C$ with $x^2=X$, $y^2=Y$. Then
--
--   $$\log\bigl(|y+x|^{2/3}+|y-x|^{2/3}\bigr)\le\log2+\frac{\operatorname{logHt}(A,J,C)}{3}.$$
--
--   This is the archimedean size bound (the constant $A$ of the global cyclic inequality) for the hexagonal shape, whose exponent is $2/n_{\text{hex}}=2/3$.
-- source:
--   F. Tariolle, A Lean Proof of the Brocard–Ramanujan Conjecture, https://arxiv.org/abs/2612.26449, Section 2 (proof of Lemma 3). Lean: https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Beal/Cyclic/DegreeSixBound.lean#L230-L257

import Definitions.hex_a2.hex_5e.Def_OAI_NumberTheory_Beal_Cyclic_Cover
import Definitions.hex_f2.hex_8a.Def_OAI_NumberTheory_Beal_Jets
import Definitions.hex_6a.hex_b5.Def_OAI_NumberTheory_Beal_Cyclic_Global
import Definitions.hex_8f.hex_3f.Def_OAI_NumberTheory_Beal_Cyclic_Local
import Definitions.hex_5e.hex_76.Def_OAI_NumberTheory_Beal_PrimitiveSum
import Definitions.hex_0a.hex_d1.Def_OAI_NumberTheory_Beal_Numerics_Raw
import Definitions.hex_6c.hex_8a.Def_OAI_NumberTheory_Beal_Numerics_Interval
import Definitions.hex_e4.hex_2b.Def_OAI_NumberTheory_Beal_Numerics_Exp
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open OAI OAI.NumberTheory OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape Real
variable {A J C a b : ℕ} {i j : ℝ} {p : Nat.Primes}
variable {s : Bool} {m M : ℝ}
variable {x y : PadicAlgCl p.val} {X Y : ℤ}

theorem OAI.NumberTheory.Beal.Cyclic.DegreeSix.arch (h : PrimitiveSum A J C) (hX : X.natAbs = A) (hY : Y.natAbs = J) (hd : Y-X = C)
    {x y : ℂ} (hx : x^2 = X) (hy : y^2 = Y) :
    log (‖y+x‖ ^ ((2:ℝ)/hex.n) + ‖y-x‖ ^ ((2:ℝ)/hex.n)) ≤ log 2 + logHt A J C / 3 := by sorry
