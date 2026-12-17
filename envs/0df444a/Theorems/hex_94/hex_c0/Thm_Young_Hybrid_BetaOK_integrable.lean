-- Prove2me | Theorems.hex_94.hex_c0.Thm_Young_Hybrid_BetaOK_integrable
-- name    : Young.Hybrid.BetaOK.integrable
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:17:55.937955+00:00
-- url     : https://prove2.me/theorems/94c03a82-cc47-566c-8e06-7429f8675ef7
-- title:
--   Lemma BetaOK.integrable (module BilCalc)
-- statement:
--   An auxiliary lemma of the formalisation, stated exactly by the Lean declaration below (no prose statement exists in the source; the formal statement is authoritative):
--
--   ```lean
--   theorem BetaOK.integrable {β : ι → ℝ → ℂ} (h : BetaOK β) (j : ι) : Integrable (β j)
--   ```
--
--   It is used in the proofs of `Young.Hybrid.bilBound_tsum`, `Young.Hybrid.bilForm_tsum`.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `BilCalc`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/BilCalc.lean#L35-L36

import Definitions.hex_dd.hex_26.Def_Young_Hybrid_BilCalc
import Mathlib

open Finset MeasureTheory
open scoped ComplexConjugate
open Young
open Young.Hybrid
variable {ι ι₁ ι₂ : Type*}

theorem Young.Hybrid.BetaOK.integrable {β : ι → ℝ → ℂ} (h : BetaOK β) (j : ι) : Integrable (β j) := by sorry
