-- Prove2me | Theorems.hex_68.hex_82.Thm_CommutativeRankNC_Approximation_Aux_lemma_2_1_circuit
-- name    : CommutativeRankNC.Approximation.Aux.lemma_2_1_circuit
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T11:15:44.065698+00:00
-- url     : https://prove2.me/theorems/6882af28-c867-58f8-ad62-03588a55a934
-- title:
--   Lemma 2.1 (circuit part): uniform NC² field arithmetic
-- statement:
--   This is the computational content of Lemma 2.1.
--
--   There is one logspace-uniform family of Boolean circuits of polynomial size and depth $O(\log^2 N)$ (Boolean $\mathrm{NC}^2$) such that for every $m\ge2$ and all field codes $a,b<q=2^{\lceil\log_2 m\rceil}$, on the input consisting of $m$ in unary followed by the $r$-bit codes of $a$ and $b$, the circuit outputs the $r$-bit codes of
--
--   $$f,\qquad a+b,\qquad a\cdot b,\qquad a^{-1}$$
--
--   in $\mathbb F_q=\mathbb F_2[z]/(f)$, where $f$ is the trial-division irreducible polynomial (and $0^{-1}=0$ by totalization).
--
--   **Formalization Note** The input and output codes are `fieldInputCode` and `fieldOutputCode` of the mission definitions; uniformity and resources are `BooleanNC 2`.
-- source:
--   Lakhani–Mukhopadhyay, Approximating commutative rank of matrix spaces in NC (STOC 2027 #458), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/458.pdf, Lemma 2.1, p.9 (proof p.9)

import Definitions.hex_a6.hex_d2.Def_CommutativeRankNC_Approximation_ConstructionCodes

namespace CommutativeRankNC.Approximation

theorem Aux.lemma_2_1_circuit :
    ∃ F : (N : ℕ) → BooleanCircuit N, BooleanNC 2 F ∧
      ∀ m : ℕ, 2 ≤ m → ∀ a < fieldCard m, ∀ b < fieldCard m,
        booleanEval (F (fieldInputCode m a b).length) (fieldInputCode m a b) =
          fieldOutputCode m a b := by sorry

end CommutativeRankNC.Approximation
