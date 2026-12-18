-- Prove2me | Theorems.hex_a0.hex_5d.Thm_IntersubjGPT_example_4
-- name    : IntersubjGPT.example_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:47:31.436571+00:00
-- url     : https://prove2.me/theorems/a05dc809-9d8b-52e8-ad8c-d2c629d3f77f
-- title:
--   Example 4 — elementwise sharp and extremal but not completely intersubjective; a joint measurement of completely intersubjective B, C
-- statement:
--   Let $S=\{x\in\mathbb R^5:x_i\ge0,\ x_5\le x_1+x_4,\ x_5\le x_2+x_3,\ x_1+x_2+x_3+x_4=1\}$, $a_i(x)=x_i$, $A=(a_1,a_2,a_3,a_4)$, $B=(a_1+a_2,a_3+a_4)$, $C=(a_1+a_3,a_2+a_4)$ and $s_i=(\delta_{1i},\delta_{2i},\delta_{3i},\delta_{4i},0)$. Then:
--
--   1. $A$ is a measurement that is elementwise sharp and an extreme point of $M_S(4)$, but not completely intersubjective;
--   2. $A$ (with outcome $a_{2x+y-2}$ at the pair $(x,y)$, i.e. $a_1,a_2,a_3,a_4$ at $(1,1),(1,2),(2,1),(2,2)$) is a joint measurement of $B$ and $C$, and $B$ and $C$ are completely intersubjective;
--   3. the $s_i$ are states, $A$ perfectly distinguishes $(s_1,\dots,s_4)$, and every measurement $A'\in M_S(4)$ with $a'_i(s_i)=1$ for all $i$ equals $A$.
--
--   A joint measurement of completely intersubjective measurements need not be completely intersubjective, and a perfectly distinguishable family need not be perfectly distinguished by a completely intersubjective measurement.
--
--   **Formalization Note** A GPT system is a compact convex set $S$ in a real topological vector space, separated by effects (`GPTSystem`). Effects are functions $S\to\mathbb R$ (so two effects are equal iff they agree on every state) that are affine on $S$ and take values in $[0,1]$; they are ordered pointwise, and $1_S$ is the constant function $1$.
--
--   Differences from the source:
--   - encoding: A is a joint measurement of B and C → the family (x, y) ↦ a_{2x+y+1} (0-based x, y) lies in JM(B, C); reason: the identification of the four outcomes of A with the outcome pairs of (B, C) that the marginals require
-- source:
--   Umekawa, Ono, Arai, Intersubjectivity as a principle determining physical observables and non-classicality, arXiv:2603.01575v2, Example 4, p. 8

import Mathlib
import Definitions.hex_b9.hex_97.Def_IntersubjGPT_Measurements
import Definitions.hex_78.hex_63.Def_IntersubjGPT_GPTSystem
import Definitions.hex_30.hex_6b.Def_IntersubjGPT_Examples

namespace IntersubjGPT

/-- Example 4 (p. 8; proofs pp. 13-14). For the five-dimensional state space and `aᵢ(x) = xᵢ`:
`A = (a₁, a₂, a₃, a₄)` is elementwise sharp and extremal but not completely intersubjective; `A` is
a joint measurement of the completely intersubjective `B = (a₁ + a₂, a₃ + a₄)` and
`C = (a₁ + a₃, a₂ + a₄)`; the states `sᵢ = (δ_{1i}, δ_{2i}, δ_{3i}, δ_{4i}, 0)` are perfectly
distinguished by `A` and by no other measurement. -/
theorem example_4 :
    ex4A ∈ Meas (effects ex4State) 1 (Fin 4) ∧
      IsElementwiseSharp (effects ex4State) 1 ex4A ∧
      ex4A ∈ Set.extremePoints ℝ (Meas (effects ex4State) 1 (Fin 4)) ∧
      ¬ IsCompletelyIntersubjective (effects ex4State) 1 ex4A ∧
      ex4AJoint ∈ JM (effects ex4State) 1 ex4B ex4C ∧
      IsCompletelyIntersubjective (effects ex4State) 1 ex4B ∧
      IsCompletelyIntersubjective (effects ex4State) 1 ex4C ∧
      (∀ i, ex4StateVec i ∈ ex4State) ∧
      (∀ (i : Fin 4) (h : ex4StateVec i ∈ ex4State), ex4A i ⟨ex4StateVec i, h⟩ = 1) ∧
      (∀ A' ∈ Meas (effects ex4State) 1 (Fin 4),
        (∀ (i : Fin 4) (h : ex4StateVec i ∈ ex4State), A' i ⟨ex4StateVec i, h⟩ = 1) →
          A' = ex4A) := by sorry

end IntersubjGPT
