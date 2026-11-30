-- Prove2me | Theorems.hex_56.hex_72.Thm_ChvatalOneHard398_SAT_extendResidue_extra
-- name    : ChvatalOneHard398.SAT.extendResidue_extra
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T12:22:08.448331+00:00
-- url     : https://prove2.me/theorems/56720a83-0010-5ece-a630-b2eff2e2c288
-- title:
--   Residue gadget: quotient variables, fixing and gate counts
-- statement:
--   Bookkeeping facts about the residue gadget of Lemma 20 (`extendResidue`).
--
--   Let $X_0$ be a functional formulation, let $u_1,\dots,u_k$ be variables of $X_0$ (so $u_i<\dim X_0$), let $\alpha_1,\dots,\alpha_k$ be the weights (one per variable) and let $K$ be the modulus, $L$ = `residueBits K`. Let $X$ be the formulation obtained by appending the residue template and let $\kappa$ be the integral linear quotient function returned with it. Then
--
--   1. every variable occurring in $\kappa$ is a variable of $X$ (its index is $<\dim X$);
--   2. exactly $2k$ fixings are added (the last carry of each addition and of each subtraction);
--   3. exactly $2+k(3L+1)$ gates are added (two constant gates, and for each term three $L$-digit arithmetic steps and one quotient gate).
--
--   These counts are used to bound the size of the residue formulas of Lemma 21 and to evaluate the quotient functions on restricted vectors.
--
--   **Formalization Note.** The variables of the template are renamed by $j\mapsto u_j$ for $j<k$ and $j\mapsto \dim X_0+(j-k)$ otherwise.
-- source:
--   Alberto Del Pia, 0/1 integer programming over polytopes of Chvátal rank one is as hard as lattice problems, STOC 2027 submission #398, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/398.pdf, Section 5.2, proof of Lemma 20 (pp. 21-22): 'Each of the 3k additions and subtractions introduces L functional constraints, and there are k + 2 others'

import Mathlib
import Definitions.hex_0b.hex_51.Def_ChvatalOneHard398_SAT_Functional

namespace ChvatalOneHard398.SAT

theorem extendResidue_extra (X0 : Functional) (u weights : List ℕ) (K : ℕ)
    (hu : u.length = weights.length) (hlt : ∀ v ∈ u, v < X0.dim) :
    (∀ uz ∈ (extendResidue X0 u weights K).quotient,
        uz.1 < (extendResidue X0 u weights K).model.dim) ∧
    (extendResidue X0 u weights K).model.fixings.length = X0.fixings.length + 2 * weights.length ∧
    (extendResidue X0 u weights K).model.gates.length =
      X0.gates.length + 2 + weights.length * (3 * residueBits K + 1) := by sorry

end ChvatalOneHard398.SAT
