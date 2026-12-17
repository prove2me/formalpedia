-- Prove2me | Theorems.hex_c3.hex_e7.Thm_OAI_NumberTheory_Beal_Cyclic_Brocard_oriented_local
-- name    : OAI.NumberTheory.Beal.Cyclic.Brocard.oriented_local
-- status  : Proved
-- author  : @Tariolle
-- created : 2026-12-17T00:56:17.137491+00:00
-- url     : https://prove2.me/theorems/c3e75461-d3a2-5be4-a76b-d4765ef91656
-- title:
--   Hexagonal local estimate for the Brocard primitive sum
-- statement:
--   Let $p$ be a prime and $(A,J,1)$ a primitive sum with
--
--   $$v_2(A)+v_2(J)\ge1,\qquad v_3(A)+v_3(J)\ge5.$$
--
--   Let $X,Y$ be integers with $|X|=A$, $|Y|=J$, $Y-X=1$, and let $x,y$ be $p$-adic algebraic numbers with $x^2=X$, $y^2=Y$. Then
--
--   $$\operatorname{Local}_{\text{hex}}\Bigl(p,4,\tfrac{y+x}{y-x},\operatorname{contribution}(A,J)(p)\Bigr)\quad\text{and}\quad\operatorname{padMin}_{\text{hex}}(y+x,\,y-x)=0.$$
--
--   This is the local hypothesis of the global cyclic height inequality for the single pair $(y+x,\,y-x)$, at every prime simultaneously.
-- source:
--   F. Tariolle, A Lean Proof of the Brocard–Ramanujan Conjecture, https://arxiv.org/abs/2612.26449, Section 2 (proof of Lemma 3). Lean: https://github.com/Tariolle/brocard-ramanujan/blob/8b32ea8c3760efc3223aad0cb3e71935fa5222fc/lean/HeightBridge.lean#L36-L70

import Definitions.hex_a2.hex_5e.Def_OAI_NumberTheory_Beal_Cyclic_Cover
import Definitions.hex_f2.hex_8a.Def_OAI_NumberTheory_Beal_Jets
import Definitions.hex_6a.hex_b5.Def_OAI_NumberTheory_Beal_Cyclic_Global
import Definitions.hex_8f.hex_3f.Def_OAI_NumberTheory_Beal_Cyclic_Local
import Definitions.hex_5e.hex_76.Def_OAI_NumberTheory_Beal_PrimitiveSum
import Definitions.hex_0a.hex_d1.Def_OAI_NumberTheory_Beal_Numerics_Raw
import Definitions.hex_6c.hex_8a.Def_OAI_NumberTheory_Beal_Numerics_Interval
import Definitions.hex_e4.hex_2b.Def_OAI_NumberTheory_Beal_Numerics_Exp
import Definitions.hex_06.hex_a2.Def_OAI_NumberTheory_Beal_Cyclic_Brocard_Defs
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Data.Fin.VecNotation
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open OAI OAI.NumberTheory OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape OAI.NumberTheory.Beal.Cyclic.Brocard Real
variable {p : Nat.Primes} {x y : PadicAlgCl p.val} {X Y : ℤ} {A J : ℕ}

theorem OAI.NumberTheory.Beal.Cyclic.Brocard.oriented_local (h : PrimitiveSum A J 1)
    (h2 : 1 ≤ A.factorization 2 + J.factorization 2)
    (h3 : 5 ≤ A.factorization 3 + J.factorization 3)
    (hX : X.natAbs = A) (hY : Y.natAbs = J)
    (hd : Y-X = (1:ℕ)) (hx : x^2 = X) (hy : y^2 = Y) :
    hex.Local p 4 ((y+x)/(y-x)) (contribution A J p) ∧ hex.padMin (y+x) (y-x) = 0 := by sorry
