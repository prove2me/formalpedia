-- Prove2me | Theorems.hex_a3.hex_13.Thm_QSampVerif_runLayered_preserves_born_weight
-- name    : QSampVerif.runLayered_preserves_born_weight
-- status  : Proved
-- author  : @ethanlee515
-- created : 2026-12-02T17:25:12.904521+00:00
-- url     : https://prove2.me/theorems/a3130c53-e63a-5870-9794-89aad2cdfe0a
-- title:
--   Layered quantum circuit evaluation preserves Born weight
-- statement:
--   Let $U$ be the evaluation of a layered circuit over the mission's instruction set $H,S,T,X,\mathrm{CNOT}$. For every input amplitude vector $\psi$ on $n$ qubits,
--
--   $$
--   \sum_{y\in\{0,1\}^n}|(U\psi)(y)|^2=\sum_{y\in\{0,1\}^n}|\psi(y)|^2.
--   $$
--
--   This norm conservation applies to unnormalized vectors and to the sequential evaluation of the instructions even when listed within the same layer. It is used to normalize circuit output distributions, including the rejection branch of the resampling circuit in Lemma 14.1.
-- source:
--   Chung, Cojocaru, Lee, Lin, Classical Verification of Quantum Sampling with Negligible Error, Lemma 14.1 (resampling), p.184 (PDF 185), normalization of the resampling circuit.

import Definitions.hex_2a.hex_7f.Def_QAlgorithms_Defs_Complexity

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms.Complexity

theorem runLayered_preserves_born_weight {n : ℕ} (c : Layered n) (ψ : QState n) :
    (∑ y, ‖runLayered c ψ y‖ ^ 2) = ∑ y, ‖ψ y‖ ^ 2 := by sorry

end QSampVerif
