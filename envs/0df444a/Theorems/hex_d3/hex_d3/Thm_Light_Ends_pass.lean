-- Prove2me | Theorems.hex_d3.hex_d3.Thm_Light_Ends_pass
-- name    : Light.Ends.pass
-- status  : Proved
-- author  : @wurtle
-- created : 2026-10-14T15:04:19.562185+00:00
-- url     : https://prove2.me/theorems/d3d35606-3299-4ead-b278-e1de56f576aa
-- title:
--   A verified rule for sequential memory passes
-- statement:
--   Consider a Light state with locals $\lambda$, memory $\mu$, and destination $b$. Let $\mu_j$ overwrite exactly the first $j$ destination cells with $f(0),\ldots,f(j-1)$, where $f:\mathbb N\to\mathbb Z$, and set $\lambda_j=\lambda[c\mapsto j]$. Assume the expression $e$ is safe and evaluates to $f(j)$ in $(\lambda_j,\mu_j)$ for every $j<n$.
--
--   Suppose locals $x,y$, both distinct from $c$, hold $n,b$; the destination satisfies $b+n\le\mathrm{space}\le\mathrm{word}$; and the desired postcondition $Q$ holds at $(\lambda_n,\mu_n)$. Whenever
--   $$
--   n\bigl(\operatorname{cost}(e)+12\bigr)+6\le T,
--   $$
--   the pass writing $e$ to cell $b+j$ at round $j$ terminates within $T$ steps and establishes $Q$, in any program and depth context.
--
--   This provides a reusable execution rule for array-writing loops.
-- source:
--   https://github.com/c0ldzy17/three-sum-lean/blob/2b639655e07421b9ac743de9090459bab473a7c0/Submission/ThreeSumApsp/Lang/Lib/Pass.lean#L43-L69

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/

import Definitions.hex_a1.hex_6e.Def_APSPSource_RemainingDefinitions
import Definitions.hex_0f.hex_0f.Def_APSPSource_ThreeSumApsp_Lang_Logic
import Definitions.hex_63.hex_d0.Def_APSPSource_ThreeSumApsp_Lang_Regions
import Definitions.hex_c7.hex_e5.Def_APSPSource_ThreeSumApsp_Lang_Syntax
import Definitions.hex_d9.hex_a2.Def_ThreeSum1962Source_Bundle01
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Int.Notation
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Data.Nat.Count
import Mathlib.Data.Nat.Notation
import Mathlib.Data.Nat.SuccPred
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Logic.Function.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Theorems.hex_ab.hex_8c.Thm_Light_Ends_for
import Theorems.hex_85.hex_9e.Thm_Light_Ends_of_blockSafe


set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false


open Light
variable {lim : Limits} {P : Program} {d : ℕ}
variable {μ : ℕ → ℤ} {dst j : ℕ} {f : ℕ → ℤ}

theorem Light.Ends.pass {c x y n T : ℕ} {e : Expr} {loc : ℕ → ℤ} {Q : State → Prop} (f : ℕ → ℤ)
    (round : ∀ j < n, e.Safe lim ⟨Function.update loc c j, wrote μ dst f j⟩ ∧
      e.val ⟨Function.update loc c j, wrote μ dst f j⟩ = f j)
    (done : Q ⟨Function.update loc c n, wrote μ dst f n⟩)
    (hw : (lim.space : ℤ) ≤ lim.word) (hdst : dst + n ≤ lim.space) (hlen : loc x = n)
    (haddr : loc y = dst) (hx : x ≠ c := by decide) (hy : y ≠ c := by decide)
    (hT : n * (e.cost + 12) + 6 ≤ T := by first
                                            |
                                              ((simp only [Light.Stmt.blockCost, Light.Cond.cost, Light.Expr.cost,
                                                    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ]);
                                                (first
                                                  | omega
                                                  | ((ring_nf); (omega))))
                                            | omega
                                            |
                                              (simp [] <;>
                                                  first
                                                  | omega
                                                  | ((ring_nf); (omega)))) :
    Ends lim P d (pass c (v x) (v y) e) ⟨loc, μ⟩ T Q := by
  sorry
