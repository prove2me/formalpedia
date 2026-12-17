-- Prove2me | Theorems.hex_ad.hex_95.Thm_OAI_NumberTheory_Beal_Cyclic_Brocard_height_of_global
-- name    : OAI.NumberTheory.Beal.Cyclic.Brocard.height_of_global
-- status  : Proved
-- author  : @Tariolle
-- created : 2026-12-17T00:56:20.66303+00:00
-- url     : https://prove2.me/theorems/ad95733b-bc62-5de1-90db-96c8bc96baf1
-- title:
--   Height bound for consecutive primitive sums from the global inequality
-- statement:
--   Assume the global cyclic height inequality for the cyclic local predicate. Let $(A,J,1)$ be a primitive sum with $v_2(A)+v_2(J)\ge1$ and $v_3(A)+v_3(J)\ge5$. Then
--
--   $$\sum_p\operatorname{contribution}(A,J)(p)\,\log p\ \le\ \max\Bigl(\frac{\operatorname{logHt}(A,J,1)}3,\ 10\Bigr)+2.333.$$
--
--   Only the global inequality is assumed; the archimedean bound, the inverse-stable envelope and the local estimates at every prime are proved. It is the arithmetic heart of the reduction of Brocard's problem to the cyclic height inequality.
-- source:
--   F. Tariolle, A Lean Proof of the Brocard–Ramanujan Conjecture, https://arxiv.org/abs/2612.26449, Lemma 3 (oriented height bound). Lean: https://github.com/Tariolle/brocard-ramanujan/blob/8b32ea8c3760efc3223aad0cb3e71935fa5222fc/lean/HeightBridge.lean#L71-L105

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

theorem OAI.NumberTheory.Beal.Cyclic.Brocard.height_of_global (hg : Global Shape.Local)
    (h : PrimitiveSum A J 1) (h2 : 1 ≤ A.factorization 2 + J.factorization 2)
    (h3 : 5 ≤ A.factorization 3 + J.factorization 3) :
    primeSum (contribution A J) ≤ max (logHt A J 1 / 3) 10 + 2.333 := by sorry
