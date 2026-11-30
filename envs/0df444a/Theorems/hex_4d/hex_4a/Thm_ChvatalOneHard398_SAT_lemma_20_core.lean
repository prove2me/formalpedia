-- Prove2me | Theorems.hex_4d.hex_4a.Thm_ChvatalOneHard398_SAT_lemma_20_core
-- name    : ChvatalOneHard398.SAT.lemma_20_core
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T12:19:19.539279+00:00
-- url     : https://prove2.me/theorems/4d4a12f6-f786-5b34-bf16-a12853e57311
-- title:
--   Lemma 20 (residue gadget), correctness part
-- statement:
--   This is Lemma 20 of the source without its polynomial-time clause: the correctness of the binary residue gadget.
--
--   Let $X_0$ be a valid functional formulation, let $u_1,\dots,u_k$ ($k\ge1$) be variables of $X_0$, let $\alpha_1,\dots,\alpha_k\ge0$ be integer weights and let $K\ge1$. Let $L$ be the least integer with $2^L\ge 2K$ (`residueBits K`). Appending the residue template of the source (two constant gates, then for each term an addition of $(\alpha_i \bmod K)x_{u_i}$, a comparison with $K$, a quotient bit $q_i$ and a conditional subtraction of $Kq_i$, each arithmetic step being $L$ full-adder gates) yields a formulation $X$ (`extendResidue X0 u weights K`) with outputs $\rho_0,\dots,\rho_{L-1}$ and an integral linear function $\kappa$ such that:
--
--   1. $X$ is valid, has the same free variables and multiple-choice constraints as $X_0$, extends the gate list and the fixing list of $X_0$, has at most $|X_0|_{\mathrm{gates}}+6kL$ gates, and every new gate has at most three inputs and at most two outputs; the $\rho_l$ are $L$ outputs of $X$;
--   2. for every $x\in X$,
--   $$\sum_{i}\alpha_i x_{u_i}=K\,\kappa(x)+\sum_{l<L}2^l x_{\rho_l};$$
--   3. every integral $x^0\in X_0$ extends to exactly one integral $x\in X$, and in every integral extension the outputs $\rho_l$ carry the binary digits of $\big(\sum_i\alpha_i x^0_{u_i}\big)\bmod K$.
--
--   This is the arithmetic workhorse of the residue encodings $X(p,h,H,D,t)$ of Section 5.3 (Lemma 21).
--
--   **Formalization Note.** Identical to the milestone statement `lemma_20` with the `PolyTime` conjunct removed.
-- source:
--   Alberto Del Pia, 0/1 integer programming over polytopes of Chvátal rank one is as hard as lattice problems, STOC 2027 submission #398, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/398.pdf, Section 5.2, Lemma 20 (pp. 21-22)

import Mathlib
import Definitions.hex_0b.hex_51.Def_ChvatalOneHard398_SAT_Functional

namespace ChvatalOneHard398.SAT
open CombOpt.ChvatalRank

theorem lemma_20_core :
    ∀ (X0 : Functional) (u weights : List ℕ) (K : ℕ),
      X0.Valid → 1 ≤ weights.length → u.length = weights.length →
      (∀ v ∈ u, v < X0.dim) → 1 ≤ K →
      let z := extendResidue X0 u weights K
      let L := residueBits K
      z.model.Valid ∧ z.model.free = X0.free ∧ z.model.choices = X0.choices ∧
      z.model.gates.take X0.gates.length = X0.gates ∧
      z.model.fixings.take X0.fixings.length = X0.fixings ∧
      z.model.gates.length ≤ X0.gates.length + 6 * weights.length * L ∧
      (∀ g ∈ z.model.gates.drop X0.gates.length, g.inputs.length ≤ 3 ∧ g.outputs ≤ 2) ∧
      z.digits.length = L ∧ (∀ rho ∈ z.digits, rho ∈ z.model.outputIDs) ∧
      (∀ x ∈ functionalPoly z.model,
        ((List.range weights.length).map (fun i => ((weights[i]! : ℕ) : ℝ)*coord x u[i]!)).sum =
          (K : ℝ)*evalLinear z.quotient x +
            ((List.range L).map (fun l => (2 : ℝ)^l * coord x z.digits[l]!)).sum) ∧
      (∀ x0 ∈ functionalPoly X0, IsIntegralVector x0 →
        (∃! x : Fin z.model.dim → ℝ,
          x ∈ functionalPoly z.model ∧ IsIntegralVector x ∧ Extends x x0) ∧
        ∀ x ∈ functionalPoly z.model, IsIntegralVector x → Extends x x0 →
          ∀ l < L, coord x z.digits[l]! =
            if Nat.testBit
                (⌊((List.range weights.length).map (fun i =>
                  ((weights[i]! : ℕ) : ℝ)*coord x0 u[i]!)).sum⌋ % (K : ℤ)).toNat l
            then 1 else 0) := by sorry

end ChvatalOneHard398.SAT
