-- Prove2me | Theorems.hex_7b.hex_0e.Thm_Liu2026_pauli_avg
-- name    : Liu2026.pauli_avg
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T21:56:29.320439+00:00
-- url     : https://prove2.me/theorems/7b0e0270-14f8-52fe-8014-621fddd2eb7c
-- title:
--   Lemma 4(c), equation (5): sum_u u K u^H = K + sum_k sigma_k K sigma_k = 2 tr(K) I
-- statement:
--   For every 2 x 2 complex K, the sum over u in {I, i sigma1, i sigma2, i sigma3} of u K u^H equals 2 tr(K) I, and so does K + sigma1 K sigma1 + sigma2 K sigma2 + sigma3 K sigma3.
-- source:
--   B. Liu, Rank-two scalar compressions and the dimension threshold for a correctable qubit, arXiv:2612.14414 (2026), Lemma 4(c), equation (5)

import Definitions.hex_54.hex_9b.Def_Liu2026_Defs
import Mathlib

namespace Liu2026

open Matrix

theorem pauli_avg (K : Matrix (Fin 2) (Fin 2) ℂ) :
    ∑ u, U4 u * K * (U4 u)ᴴ = (2 * K.trace) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      K + σ1 * K * σ1 + σ2 * K * σ2 + σ3 * K * σ3 =
        (2 * K.trace) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  sorry

end Liu2026
