-- Prove2me | Theorems.hex_7f.hex_e6.Thm_ProperEqExtensive_L55_lcp_fixpoints
-- name    : ProperEqExtensive.L55.lcp_fixpoints
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T21:12:33.928244+00:00
-- url     : https://prove2.me/theorems/7fe60151-cc36-5184-8af0-94e2d0c18e1d
-- title:
--   Lemma 5.5: circuit fixed points $=$ solutions of the gate LCP
-- statement:
--   This is the circuit part of Lemma 5.5: the fixed points of an arithmetic circuit are exactly the solutions of its gate-by-gate LCP constraints.
--
--   Let $C$ be a well-formed arithmetic circuit with $n$ inputs and $n$ outputs, computing $F:\mathbb R^n\to\mathbb R^n$, and let $z\in\mathbb R^n$. Then
--   $$\exists y\ \Bigl(\mathrm{LcpClauses}(C,z,y)\ \wedge\ y[\mathrm{out}_o]=z_o\ \ \forall o\Bigr)\iff F(z)=z .$$
--
--   Here $y$ assigns a real value to every gate, and $\mathrm{LcpClauses}(C,z,y)$ consists of the constraints listed below. The outputs read off from $y$ must equal the input $z$.
--   1. Linear equality constraints for the input, constant, $+,-,\times$ gates.
--   2. For each max gate $i=\max\{a,b\}$, the complementarity system $y[i]\ge y[a]$, $y[i]\ge y[b]$, $(y[i]-y[a])(y[i]-y[b])=0$.
--   3. Symmetrically for min gates.
--
--   For a piecewise linear circuit (multiplication only by constants) with $\epsilon$ as one of the inputs, the constraints are linear in $z$, $y$, $\epsilon$ plus complementarity conditions. This gives the statement of Lemma 5.5 that the solutions of an LCP whose parameters are linear in $\epsilon$ correspond to the points $z$ with $F(\epsilon,z)=z$.
--
--   **Formalization Note** The input assignment is `Circuit.extend z`, and $\mathrm{out}_o$ is `C.outs.getD o 0`. $F$ is `C.toFun n`, and `C.HasShape n n` says $C$ is well formed with $n$ inputs and $n$ outputs.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Lemma 5.5 and its proof (gate encodings; max gate a = max{b,c} iff a>=b, a>=c, (a-b)(a-c)=0), p. 14 (PDF p. 16).

import Mathlib
import Definitions.hex_50.hex_f8.Def_ProperEqExtensive_L55Lcp

namespace ProperEqExtensive.L55

open ProperEqExtensive

theorem lcp_fixpoints (C : Circuit) (n : ℕ) (hC : C.HasShape n n) (z : Fin n → ℝ) :
    (∃ y : ℕ → ℝ, C.LcpClauses (Circuit.extend z) y ∧ ∀ o : Fin n, y (C.outs.getD o 0) = z o) ↔
      C.toFun n z = z := by sorry

end ProperEqExtensive.L55
