-- Prove2me | Theorems.hex_97.hex_0c.Thm_OAI_NumberTheory_Beal_Cyclic_Brocard_jets
-- name    : OAI.NumberTheory.Beal.Cyclic.Brocard.jets
-- status  : Proved
-- author  : @Tariolle
-- created : 2026-12-17T00:56:13.826213+00:00
-- url     : https://prove2.me/theorems/970c0f6f-ce08-503b-a84f-63751da16560
-- title:
--   Two-sided jet bounds for $\frac{y+x}{y-x}$ when $Y-X=1$
-- statement:
--   Let $p$ be a prime, let $(A,J,1)$ be a primitive sum, and let $X,Y$ be integers with $|X|=A$, $|Y|=J$ and $Y-X=1$. Let $x,y$ be $p$-adic algebraic numbers with $x^2=X$ and $y^2=Y$, and put $t=\frac{y+x}{y-x}$. Then $y+x$ and $y-x$ are $p$-adic units, and
--
--   $$t-1\ \text{has jet bound}\ \Bigl(\tfrac{v_p(A)}2,\ \tfrac{v_p(A)}2-1\Bigr),\qquad t+1\ \text{has jet bound}\ \Bigl(\tfrac{v_p(J)}2,\ \tfrac{v_p(J)}2-1\Bigr).$$
--
--   The estimate is uniform: it holds at every prime, including $p=2$ and primes dividing $A$ or $J$ exactly once. It turns the factorisation of the two consecutive numbers $A$ and $J=A+1$ into jet bounds for the cyclic local predicate.
-- source:
--   F. Tariolle, A Lean Proof of the Brocard–Ramanujan Conjecture, https://arxiv.org/abs/2612.26449, Section 2 (proof of Lemma 3). Lean: https://github.com/Tariolle/brocard-ramanujan/blob/8b32ea8c3760efc3223aad0cb3e71935fa5222fc/lean/LowJets.lean#L41-L60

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

theorem OAI.NumberTheory.Beal.Cyclic.Brocard.jets (h : PrimitiveSum A J 1) (hX : X.natAbs = A) (hY : Y.natAbs = J)
    (hd : Y-X = (1:ℕ)) (hx : x^2 = X) (hy : y^2 = Y) :
    VExact p.val (y+x) 0 ∧ VExact p.val (y-x) 0 ∧
    JBound ((y+x)/(y-x) - 1) ((A.factorization p.val : ℝ)/2)
      ((A.factorization p.val : ℝ)/2 - 1) ∧
    JBound ((y+x)/(y-x) - -1) ((J.factorization p.val : ℝ)/2)
      ((J.factorization p.val : ℝ)/2 - 1) := by sorry
