-- Prove2me | Theorems.hex_7f.hex_c0.Thm_OAI_NumberTheory_Beal_Cyclic_Brocard_marked
-- name    : OAI.NumberTheory.Beal.Cyclic.Brocard.marked
-- status  : Proved
-- author  : @Tariolle
-- created : 2026-12-17T00:56:29.777336+00:00
-- url     : https://prove2.me/theorems/7fc01b27-d086-5c50-9dd5-adecac70491e
-- title:
--   Local gain at a marked place for the hexagonal shape
-- statement:
--   Let $p$ be a prime, $s$ a flag type (short or long, with sign $\varepsilon_s=+1$ or $-1$), and $k\ge1$, with $k\ge5$ when $p=3$. If a $p$-adic algebraic number $x$ satisfies the jet bound
--
--   $$x-\varepsilon_s\ \text{has jet bound}\ \Bigl(\tfrac k2,\ \tfrac k2-1\Bigr),$$
--
--   then the hexagonal local predicate holds with parameter $q=4$ and gain $\operatorname{gain}(p,s,k)$:
--
--   $$\operatorname{Local}_{\text{hex}}\bigl(p,4,x,\operatorname{gain}(p,s,k)\bigr).$$
--
--   It converts the jet bounds of the Brocard configuration into the explicit per-prime gains $0.309$ (short flags) and $0.155$ (long flags) per unit of valuation.
-- source:
--   F. Tariolle, A Lean Proof of the Brocard–Ramanujan Conjecture, https://arxiv.org/abs/2612.26449, Section 2 (proof of Lemma 3). Lean: https://github.com/Tariolle/brocard-ramanujan/blob/8b32ea8c3760efc3223aad0cb3e71935fa5222fc/lean/LowJets.lean#L71-L98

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

theorem OAI.NumberTheory.Beal.Cyclic.Brocard.marked (s : Bool) {k : ℕ} (hk : 0 < k) (h3 : p.val = 3 → 5 ≤ k)
    (h : JBound (x - ε s) ((k:ℝ)/2) ((k:ℝ)/2 - 1)) :
    hex.Local p 4 x (gain p s k) := by sorry
