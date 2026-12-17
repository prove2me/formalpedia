-- Prove2me | Theorems.hex_69.hex_62.Thm_Young_Hybrid_bnrm_sq
-- name    : Young.Hybrid.bnrm_sq
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:17:55.528914+00:00
-- url     : https://prove2.me/theorems/6962e57f-a890-527d-9f87-39ee401fc847
-- title:
--   Lemma bnrm_sq (module BilCalc)
-- statement:
--   An auxiliary lemma of the formalisation, stated exactly by the Lean declaration below (no prose statement exists in the source; the formal statement is authoritative):
--
--   ```lean
--   theorem bnrm_sq (J : Finset ι) (β : ι → ℝ → ℂ) : bnrm J β ^ 2 = ∑ j ∈ J, ∫ t, ‖β j t‖ ^ 2
--   ```
--
--   It is used in the proofs of `Young.Hybrid.dualBound_of_sideSieve`.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `BilCalc`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/BilCalc.lean#L51-L52

import Definitions.hex_dd.hex_26.Def_Young_Hybrid_BilCalc
import Mathlib

open Finset MeasureTheory
open scoped ComplexConjugate
open Young
open Young.Hybrid
variable {ι ι₁ ι₂ : Type*}

theorem Young.Hybrid.bnrm_sq (J : Finset ι) (β : ι → ℝ → ℂ) : bnrm J β ^ 2 = ∑ j ∈ J, ∫ t, ‖β j t‖ ^ 2 := by sorry
