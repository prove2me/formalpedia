-- Prove2me | Theorems.hex_af.hex_05.Thm_MixedEFM_PolyAlg_core_alg
-- name    : MixedEFM.PolyAlg.core_alg
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T04:11:14.996483+00:00
-- url     : https://prove2.me/theorems/af058557-e479-583c-afaa-7ad5b77dc107
-- title:
--   Polynomial-time EF1 and envy-freeable allocation for goods and chores (core algorithm)
-- statement:
--   **Polynomial-time computation of an EF1 and envy-freeable allocation of indivisible goods and chores (core algorithm on rational matrices).**
--
--   Let $N=\{1,\dots,n\}$ be a set of agents and $M=\{1,\dots,m\}$ a set of indivisible items, with $n,m\ge1$. Each agent has an additive utility $u_i$ with rational item values $u_i(g)\in\mathbb Q$ of arbitrary sign, so items may be goods for some agents and chores for others.
--
--   There is an algorithm $\mathrm{alg}$, running in time polynomial in the binary size of the utility matrix $(u_i(g))_{i\in N,g\in M}$, that outputs an allocation $A=(A_1,\dots,A_n)$ of $M$, listed as the owner of each item, with two properties.
--
--   1. $A$ is **EF1**: for all agents $i\neq j$, either $u_i(A_j)\le u_i(A_i)$, or some single item $g\in A_i\cup A_j$ satisfies
--   $$u_i(A_j\setminus\{g\})\le u_i(A_i\setminus\{g\}).$$
--   2. $A$ is **envy-freeable**: there are non-negative payments $p_1,\dots,p_n$ with
--   $$u_i(A_i)+p_i\ \ge\ u_i(A_j)+p_j \qquad\text{for all } i,j\in N.$$
--
--   This is the algorithmic half of Theorem 4.2 of the source on rational matrices, isolated from the bit-level input and output conventions, which are handled by `MixedEFM.RatInstance.selector_of_core`.
--
--   **Formalization Note** The input is the list of rows $(u_i(g))_g$ of rationals in binary (`Encoding.encRat`). The output lists the owner index of each item in unary, and its entries are the owners of the allocation $A$.
-- source:
--   arXiv:2511.04891v2 (Aziz, Lu, Mackenzie, Suzuki), Theorem 4.2, p. 12: 'For indivisible goods and chores, an EF1 and envy-freeable allocation always exists. Moreover, such an allocation can be computed in polynomial time.' (Section 4, pp. 12-28).

import Definitions.hex_ca.hex_67.Def_MixedEFM_Model
import Definitions.hex_87.hex_2c.Def_BuhaiPapers_Background_Encoding
import Definitions.hex_4c.hex_2a.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_PolyTime
import Definitions.hex_e2.hex_c7.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_List
import Definitions.hex_07.hex_e0.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Unary

open Turing.MultiTapeTM

namespace MixedEFM.PolyAlg

theorem core_alg :
    ∃ alg : List (List ℚ) → List ℕ,
      ComputableInPolyTime alg (encList (encList Encoding.encRat)) (encList encUnary) ∧
      ∀ I : RatInstance, 0 < I.n → 0 < I.m → ∃ A : Allocation (Fin I.n) (Fin I.m),
        alg (List.ofFn fun i => List.ofFn (I.value i)) =
            List.ofFn (fun g => ((A.owner g : Fin I.n) : ℕ)) ∧
          Fairness.EF1 I.toModel A ∧ Fairness.EnvyFreeable I.toModel A := by sorry

end MixedEFM.PolyAlg
