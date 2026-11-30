-- Prove2me | Theorems.hex_75.hex_f8.Thm_IntConeFPT_oracle_loop
-- name    : IntConeFPT.oracle_loop
-- status  : Proved
-- author  : @ohnesorgefelix
-- created : 2026-11-27T13:02:57.249439+00:00
-- url     : https://prove2.me/theorems/75f8c0a6-d524-4e23-a118-875505c9893d
-- title:
--   A polynomial-time controller with oracle calls is an oracle machine with $(R+1)(S+2)^{c}$ steps
-- statement:
--   This lemma turns an algorithm that alternates polynomial-time computation with oracle calls into an oracle Turing machine of the mission's model.
--
--   Words are over the alphabet $\{0,1,2,3\}$; $\mathrm{bits}(w)$ writes every letter as two bits (high bit, then low bit), and $\mathrm{frame}(x,y)$ is the word in which every letter of $x$ is preceded by $0$, followed by a $1$ and then $y$. Let $\mathrm{step}\colon\{0,1\}^*\to\{0,1\}^*$ be computable in polynomial time on a multi-tape Turing machine (the *controller*). A run of the controller with an oracle $O$ on an input $\mathrm{inp}$ is a sequence of words $\sigma_0,\dots,\sigma_R$ with $\sigma_0 = 1\cdot\mathrm{inp}$ such that
--
--   1. for $i<R$ the controller asks a query and keeps a state: $\mathrm{step}(\mathrm{bits}(\sigma_i))=\mathrm{bits}(\mathrm{frame}(q_i,\mathrm{st}_i))$, and the next word is $\sigma_{i+1}=\mathrm{frame}(\mathrm{st}_i,O(q_i))$;
--   2. in round $R$ the controller stops: $\mathrm{step}(\mathrm{bits}(\sigma_R))=\mathrm{bits}(3\cdot\mathrm{out})$.
--
--   Then there are a constant $c$ and an oracle machine, depending only on $\mathrm{step}$, such that for every oracle $O$, every predicate $G$ on queries, and every such run with $|\sigma_i|\le S$ for all $i\le R$ and $G(q_i)$ for all $i<R$, the machine with oracle $O$ on input $\mathrm{inp}$ halts with output $\mathrm{out}$ within
--
--   $$(R+1)\,(S+2)^{c}$$
--
--   steps (an oracle call counts as one step), and every query it asks satisfies $G$.
--
--   The lemma separates the machine engineering from the algorithm: an oracle algorithm of the paper (column generation with a pricing oracle, binary search with a feasibility oracle) only has to be given as a polynomial-time controller on bit strings.
--
--   **Formalization Note** The conclusion is `IntConeFPT.ORunsWithin`; the hypothesis on `step` is `Turing.MultiTapeTM.ComputableInPolyTime` with the identity embedding of `List Bool`. The sequences $\sigma$, $q$, $\mathrm{st}$ are functions on $\mathbb N$ of which only the indices up to $R$ are used. The run is a hypothesis, so the lemma also applies when the controller behaves well only for the oracles and inputs of interest.
-- source:
--   Machine-model lemma (no paper statement). Oracle algorithms as in Grötschel–Lovász–Schrijver, Geometric Algorithms and Combinatorial Optimization (Springer 1988), §1.2 (each oracle call counts as one step); used for Jansen–Ohnesorge–Schumacher, A Constructive FPT Algorithm for Integer Cone Optimization with Convex Costs, arXiv:2609.31328 (preprint), proof of Lemma 5, p.35. Built on Prove2Me theorem IntConeFPT.machine_of_polyTime (c915399e-ffca-45bd-ab96-afc891ca1a71).

import Mathlib
import Definitions.hex_10.hex_1d.Def_OnlineCRS_Combine_Sym
import Definitions.hex_7d.hex_b2.Def_IntConeFPT_Machine
import Definitions.hex_79.hex_f4.Def_IntConeFPT_OracleMachine
import Definitions.hex_4c.hex_2a.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_PolyTime

open OnlineCRS.Combine IntConeFPT

theorem IntConeFPT.oracle_loop (step : List Bool → List Bool)
    (hstep : Turing.MultiTapeTM.ComputableInPolyTime step
      (Function.Embedding.refl (List Bool)) (Function.Embedding.refl (List Bool))) :
    let bits := fun w : List Sym => w.flatMap fun s => [decide (2 ≤ s.1), decide (s.1 % 2 = 1)]
    let frame := fun (x y : List Sym) => x.flatMap (fun s => [(0 : Sym), s]) ++ 1 :: y
    ∃ c : ℕ, ∃ OM : OracleMachine,
      ∀ (O : List Sym → List Sym) (G : List Sym → Prop) (inp out : List Sym) (R S : ℕ)
        (σ q st : ℕ → List Sym),
        σ 0 = 1 :: inp →
        (∀ i < R, step (bits (σ i)) = bits (frame (q i) (st i)) ∧ G (q i) ∧
          σ (i + 1) = frame (st i) (O (q i))) →
        step (bits (σ R)) = bits (3 :: out) →
        (∀ i ≤ R, (σ i).length ≤ S) →
        ORunsWithin OM O G inp out ((R + 1) * (S + 2) ^ c) := by sorry
