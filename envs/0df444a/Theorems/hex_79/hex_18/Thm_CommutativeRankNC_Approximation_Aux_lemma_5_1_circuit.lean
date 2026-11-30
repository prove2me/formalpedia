-- Prove2me | Theorems.hex_79.hex_18.Thm_CommutativeRankNC_Approximation_Aux_lemma_5_1_circuit
-- name    : CommutativeRankNC.Approximation.Aux.lemma_5_1_circuit
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T11:15:44.536151+00:00
-- url     : https://prove2.me/theorems/79189d6e-d336-53d2-9a21-726fb1ca8eff
-- title:
--   Lemma 5.1 (circuit part): parallel enumeration of the direction family
-- statement:
--   This is the enumeration clause of Lemma 5.1.
--
--   For every fixed $k$ there is one logspace-uniform Boolean $\mathrm{NC}^2$ circuit family which, on the unary input $1^m$, outputs the list of all vectors $b\in D_{k,m}\subseteq\mathbb Q^m$, in the order of the defining list (subset sums $\tilde b=\sum_{j\in S}\epsilon^{(j)}$ of $k$ sign vectors from $H_{m+1}$, dehomogenized by $\tilde b_0$ when $\tilde b_0\neq0$), each coordinate written as a reduced rational in the self-delimiting binary code.
--
--   **Formalization Note** The output is `directionTableCode k m`; uniformity and resources are `BooleanNC 2`.
-- source:
--   Lakhani–Mukhopadhyay, Approximating commutative rank of matrix spaces in NC (STOC 2027 #458), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/458.pdf, Lemma 5.1, p.21; enumeration p.27

import Definitions.hex_a6.hex_d2.Def_CommutativeRankNC_Approximation_ConstructionCodes

namespace CommutativeRankNC.Approximation

theorem Aux.lemma_5_1_circuit (k : ℕ) :
    ∃ F : (N : ℕ) → BooleanCircuit N, BooleanNC 2 F ∧
      ∀ m : ℕ, booleanEval (F m) (List.replicate m true) = directionTableCode k m := by sorry

end CommutativeRankNC.Approximation
