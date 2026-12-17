-- Prove2me | Theorems.hex_96.hex_26.Thm_Young_Hybrid_sum_divisors_rpowNeg
-- name    : Young.Hybrid.sum_divisors_rpowNeg
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:20:53.946627+00:00
-- url     : https://prove2.me/theorems/96269e9a-6b98-542c-aaf8-8a2f7f1fa758
-- title:
--   _{d | m} d^{-eps} = prod _{p^k m} _{e <= k} p^{-eeps}
-- statement:
--   $Σ_{d | m} d^{-\varepsilon } = \prod _{p^k ∥ m} Σ_{e \le  k} p^{-e\varepsilon }$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `Multiplicity`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/Multiplicity.lean#L35-L52

import Definitions.hex_7f.hex_41.Def_Young_Hybrid_Multiplicity
import Definitions.hex_e4.hex_f5.Def_Young_Hybrid_QSplit
import Mathlib

open Finset Real
open Young
open Young.Hybrid

theorem Young.Hybrid.sum_divisors_rpowNeg {ε : ℝ} {m : ℕ} (hm : m ≠ 0) :
    ∑ d ∈ m.divisors, (d : ℝ) ^ (-ε) =
      ∏ p ∈ m.primeFactors, ∑ e ∈ range (m.factorization p + 1), ((p : ℝ) ^ (-ε)) ^ e := by sorry
