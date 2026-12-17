-- Prove2me | Theorems.hex_74.hex_b7.Thm_Young_Hybrid_bnrm_nonneg
-- name    : Young.Hybrid.bnrm_nonneg
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:18:19.796552+00:00
-- url     : https://prove2.me/theorems/74b76dbb-2c67-5b74-af3e-4e1fa5f38cd0
-- title:
--   Lemma bnrm_nonneg (module BilCalc)
-- statement:
--   An auxiliary lemma of the formalisation, stated exactly by the Lean declaration below (no prose statement exists in the source; the formal statement is authoritative):
--
--   ```lean
--   theorem bnrm_nonneg (J : Finset ι) (β : ι → ℝ → ℂ) : 0 ≤ bnrm J β
--   ```
--
--   It is used in the proofs of `Young.Hybrid.BilBound.mono`, `Young.Hybrid.bilBound_base`, `Young.Hybrid.bilBound_of_blocks`, `Young.Hybrid.bilBound_side`.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `BilCalc`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/BilCalc.lean#L33-L33

import Definitions.hex_dd.hex_26.Def_Young_Hybrid_BilCalc
import Mathlib

open Finset MeasureTheory
open scoped ComplexConjugate
open Young
open Young.Hybrid
variable {ι ι₁ ι₂ : Type*}

theorem Young.Hybrid.bnrm_nonneg (J : Finset ι) (β : ι → ℝ → ℂ) : 0 ≤ bnrm J β := by sorry
