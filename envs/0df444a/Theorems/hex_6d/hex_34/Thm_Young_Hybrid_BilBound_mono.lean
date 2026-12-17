-- Prove2me | Theorems.hex_6d.hex_34.Thm_Young_Hybrid_BilBound_mono
-- name    : Young.Hybrid.BilBound.mono
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:18:19.073605+00:00
-- url     : https://prove2.me/theorems/6d3438e6-c7b5-51a0-b334-7c25652f099b
-- title:
--   Lemma BilBound.mono (module BilCalc)
-- statement:
--   An auxiliary lemma of the formalisation, stated exactly by the Lean declaration below (no prose statement exists in the source; the formal statement is authoritative):
--
--   ```lean
--   theorem BilBound.mono {K : ι₁ → ℝ → ι₂ → ℝ → ℂ} {B B' : ℝ} (h : BilBound J₁ J₂ S₁ S₂ K B)
--       (hB : B ≤ B') : BilBound J₁ J₂ S₁ S₂ K B'
--   ```
--
--   It is used in the proofs of `Young.Hybrid.bilBound_sep`, `Young.Hybrid.e1_family_bound`, `Young.Hybrid.e2_family_bound`.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `BilCalc`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/BilCalc.lean#L82-L87

import Definitions.hex_dd.hex_26.Def_Young_Hybrid_BilCalc
import Mathlib

open Finset MeasureTheory
open scoped ComplexConjugate
open Young
open Young.Hybrid
variable {ι ι₁ ι₂ : Type*}
variable {J₁ : Finset ι₁} {J₂ : Finset ι₂} {S₁ S₂ : Set ℝ}

theorem Young.Hybrid.BilBound.mono {K : ι₁ → ℝ → ι₂ → ℝ → ℂ} {B B' : ℝ} (h : BilBound J₁ J₂ S₁ S₂ K B)
    (hB : B ≤ B') : BilBound J₁ J₂ S₁ S₂ K B' := by sorry
