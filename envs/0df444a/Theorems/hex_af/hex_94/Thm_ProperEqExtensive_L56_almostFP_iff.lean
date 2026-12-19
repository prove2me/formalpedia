-- Prove2me | Theorems.hex_af.hex_94.Thm_ProperEqExtensive_L56_almostFP_iff
-- name    : ProperEqExtensive.L56.almostFP_iff
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T20:58:16.912496+00:00
-- url     : https://prove2.me/theorems/af945f29-e8e7-5ae7-a030-6ae5dba03ca6
-- title:
--   Lemma 5.6: AlmostFP $\iff$ $\|x-F(x)\|_2\le\epsilon'$
-- statement:
--   This states that the formula $\mathrm{AlmostFP}$ in the proof of Lemma 5.6 correctly expresses almost fixed points.
--
--   Let $C$ be a well-formed arithmetic circuit with $n$ inputs and $n$ outputs, computing $F:\mathbb R^n\to\mathbb R^n$. Let $x\in\mathbb R^n$ and $\epsilon'\in\mathbb R$. Then
--
--   $$\exists y\ \Bigl(\mathrm{Clauses}(C,x,y)\ \wedge\ \sum_{o}\bigl(x_o-y[\mathrm{out}_o]\bigr)^2\le(\epsilon')^2\Bigr)\iff \|x-F(x)\|_2^2\le(\epsilon')^2 .$$
--
--   Here $\mathrm{Clauses}(C,x,y)$ is the system of gate clauses (polynomial equations for $+,-,\times$ and pairs of implications for $\max,\min$), and $\mathrm{out}_o$ is the $o$-th output gate. The left side is an existential formula of the first-order theory of the reals in the free variables $x,\epsilon'$, and it holds exactly when $x$ is an $\epsilon'$-almost fixed point of $F$. With $\epsilon'=0$ it expresses that $x$ is a fixed point. These are the formulas $\mathrm{AlmostFP}(x,\epsilon,\epsilon')$ and $\mathrm{AlmostFP}(x'',\epsilon'',0)$ used to build $\mathrm{AlmostNearBound}_\delta$ in the proof of Lemma 5.6.
--
--   **Formalization Note** Inputs are given to the circuit by `Circuit.extend x`. The output gate indices are `C.outs.getD o 0`, and $F$ is `C.toFun n`. The parameter $\epsilon$ of the source is one of the circuit inputs.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), proof of Lemma 5.6 (formula AlmostFP(x, ε, ε′)), p. 15 (PDF p. 17).

import Mathlib
import Definitions.hex_df.hex_cd.Def_ProperEqExtensive_L56Clauses

namespace ProperEqExtensive.L56

open ProperEqExtensive

theorem almostFP_iff (C : Circuit) (n : ℕ) (hC : C.HasShape n n) (x : Fin n → ℝ) (ε' : ℝ) :
    (∃ y : ℕ → ℝ, C.Clauses (Circuit.extend x) y ∧
        ∑ o : Fin n, (x o - y (C.outs.getD o 0)) ^ 2 ≤ ε' ^ 2) ↔
      ∑ o : Fin n, (x o - C.toFun n x o) ^ 2 ≤ ε' ^ 2 := by sorry

end ProperEqExtensive.L56
