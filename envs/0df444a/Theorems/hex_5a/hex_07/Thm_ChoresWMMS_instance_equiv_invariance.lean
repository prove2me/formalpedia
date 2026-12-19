-- Prove2me | Theorems.hex_5a.hex_07.Thm_ChoresWMMS_instance_equiv_invariance
-- name    : ChoresWMMS.instance_equiv_invariance
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:06:17.523507+00:00
-- url     : https://prove2.me/theorems/5a07a831-3433-58dd-a00f-6dbb69c32f80
-- title:
--   WMMS is invariant under relabeling agents and items
-- statement:
--   WMMS values and $\alpha$-WMMS fairness depend only on the instance up to renaming of agents and items.
--
--   Let $I=(N,M,w,v)$ be a chore instance. Let $e:N'\to N$ and $f:M'\to M$ be bijections, and let $I'$ be the instance on agents $N'$ and items $M'$ with
--   $$
--   w'_j=w_{e(j)},\qquad v'_j(x)=v_{e(j)}\bigl(f(x)\bigr).
--   $$
--   Then:
--
--   1. $\mathrm{WMMS}'_i=\mathrm{WMMS}_{e(i)}$ for every agent $i\in N'$;
--   2. for every $\alpha$, an allocation $A:M'\to N'$ is $\alpha$-WMMS for $I'$ if and only if the transported allocation $y\mapsto e\bigl(A(f^{-1}(y))\bigr)$ is $\alpha$-WMMS for $I$.
--
--   This is the bookkeeping step that moves a lower-bound instance built on a convenient index set to the standard form, with agents $\{1,\dots,n\}$ and items $\{1,\dots,m\}$, used in the mission paper's statements (for example Theorem 4). It does not need positivity of weights or costs.
-- source:
--   Li, Wang, Xing, 'Constant Weighted Maximin Share Approximations for Chores', arXiv:2510.06581v2, Section 2 (definition of WMMS, p. 5): the definition depends only on the instance up to relabeling.

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

namespace ChoresWMMS

open Finset

theorem instance_equiv_invariance {N M N' M' : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M]
    [DecidableEq M] [Fintype N'] [DecidableEq N'] [Nonempty N'] [Fintype M'] [DecidableEq M']
    (I : Instance N M) (e : N' ≃ N) (f : M' ≃ M) :
    (∀ i, WMMS (⟨fun j => I.w (e j), fun j x => I.v (e j) (f x)⟩ : Instance N' M') i
        = WMMS I (e i)) ∧
      ∀ (α : ℝ) (A : M' → N'),
        IsApproxWMMS (⟨fun j => I.w (e j), fun j x => I.v (e j) (f x)⟩ : Instance N' M') α A ↔
          IsApproxWMMS I α (fun y => e (A (f.symm y))) := by sorry

end ChoresWMMS
