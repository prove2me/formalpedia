-- Prove2me | Theorems.hex_cc.hex_77.Thm_Young_Hybrid_BetaOK_integrable_sq
-- name    : Young.Hybrid.BetaOK.integrable_sq
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:18:02.943069+00:00
-- url     : https://prove2.me/theorems/cc7747a4-22a8-54ab-b0f1-2560ada42aba
-- title:
--   Lemma BetaOK.integrable_sq (module BilCalc)
-- statement:
--   An auxiliary lemma of the formalisation, stated exactly by the Lean declaration below (no prose statement exists in the source; the formal statement is authoritative):
--
--   ```lean
--   theorem BetaOK.integrable_sq {β : ι → ℝ → ℂ} (h : BetaOK β) (j : ι) :
--       Integrable fun t ↦ ‖β j t‖ ^ 2
--   ```
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `BilCalc`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/BilCalc.lean#L38-L41

import Definitions.hex_dd.hex_26.Def_Young_Hybrid_BilCalc
import Mathlib

open Finset MeasureTheory
open scoped ComplexConjugate
open Young
open Young.Hybrid
variable {ι ι₁ ι₂ : Type*}

theorem Young.Hybrid.BetaOK.integrable_sq {β : ι → ℝ → ℂ} (h : BetaOK β) (j : ι) :
    Integrable fun t ↦ ‖β j t‖ ^ 2 := by sorry
