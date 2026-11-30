-- Prove2me | Theorems.hex_5d.hex_0a.Thm_RamanujanLiftTower136_Tower_loop_half_loop_conventions
-- name    : RamanujanLiftTower136.Tower.loop_half_loop_conventions
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:15:14.870691+00:00
-- url     : https://prove2.me/theorems/5d0af799-670e-5991-bbc0-d7e76190b5fd
-- title:
--   §2: loops, half-loops and their two-sheeted lifts in the rotation-map convention
-- statement:
--   This formalizes the loop and half-loop conventions of Section 2 of the paper, for graphs given by rotation maps.
--
--   **Setting.** A $d$-regular labeled multigraph on a vertex set $V$ is given by permutations $f_1,\dots,f_d$ of $V$ and an involution $j\mapsto j^*$ of the labels with $f_{j^*}=f_j^{-1}$. The diagonal entry of the adjacency operator at $t$ is the number of labels $j$ with $f_j(t)=t$. A fixed label $j=j^*$ with $f_j(t)=t$ is a *half-loop*. A two-sheeted lift is given by bits $\beta(t,j)\in\{0,1\}$, with lifted rule
--   $$((t,b),j)\longmapsto\big((f_j(t),\,b\oplus\beta(t,j)),\,j^*\big).$$
--
--   **Statement.** For every vertex $t$:
--
--   1. If $f_j(t)=t$, then $f_{j^*}(t)=t$, so loop incidences are closed under reversal.
--
--   2. The diagonal entry splits as
--   $$A(t,t)=\#\{j:f_j(t)=t\}=\#\{j=j^*:f_j(t)=t\}+\#\{j\ne j^*:f_j(t)=t\}.$$
--
--   3. The second count is even. Thus a fixed point of a pair of distinct reverse labels contributes two, like an ordinary loop, while each half-loop contributes one.
--
--   4. If $j=j^*$ and $f_j(t)=t$, then the lifted rule at label $j$ either fixes both points $(t,0),(t,1)$, when $\beta(t,j)=0$ (two half-loops above the base half-loop), or swaps them, when $\beta(t,j)=1$ (a single ordinary edge joining the two sheets).
--
--   **Formalization Note** Lift bits are Booleans and $\oplus$ is `xor`. Part 4 is stated for every label $j$ fixing $t$; the hypothesis $j=j^*$ is what makes these half-loops.
-- source:
--   Strongly explicit Ramanujan 2-lift towers via Hilbert modular forms (mission paper), Section 2 (Notation): 'A fixed point of an edge label satisfying j = j* contributes one to the diagonal and is a half-loop. A fixed point of a pair of distinct reverse-edge labels contributes two, as an ordinary loop does. ... If j = j* and f_j(t) = t, then β(t, j) = 0 gives two half-loops above the base half-loop, while β(t, j) = 1 gives a single ordinary edge joining the two sheets.'

import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.GroupTheory.Perm.Basic

namespace RamanujanLiftTower136.Tower
theorem loop_half_loop_conventions :
    ∀ {V : Type} [DecidableEq V] {d : ℕ} (f : Fin d → Equiv.Perm V) (r : Fin d → Fin d),
      Function.Involutive r → (∀ j, f (r j) = (f j)⁻¹) → ∀ t : V,
      (∀ j, f j t = t → f (r j) t = t) ∧
      (Finset.univ.filter (fun j => f j t = t)).card =
        (Finset.univ.filter (fun j => f j t = t ∧ r j = j)).card +
        (Finset.univ.filter (fun j => f j t = t ∧ r j ≠ j)).card ∧
      Even (Finset.univ.filter (fun j => f j t = t ∧ r j ≠ j)).card ∧
      (∀ (β : V → Fin d → Bool) (j : Fin d), f j t = t →
        (β t j = false → ∀ b : Bool, (f j t, xor b (β t j)) = (t, b)) ∧
        (β t j = true → ∀ b : Bool, (f j t, xor b (β t j)) = (t, !b))) := by sorry
end RamanujanLiftTower136.Tower
