-- Prove2me | Theorems.hex_ac.hex_2f.Thm_Young_Hybrid_BilBound_congr
-- name    : Young.Hybrid.BilBound.congr
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:18:19.747652+00:00
-- url     : https://prove2.me/theorems/ac2ffef3-e645-54e8-9f73-598691b700a8
-- title:
--   Lemma BilBound.congr (module BilCalc)
-- statement:
--   An auxiliary lemma of the formalisation, stated exactly by the Lean declaration below (no prose statement exists in the source; the formal statement is authoritative):
--
--   ```lean
--   theorem BilBound.congr {K K' : ι₁ → ℝ → ι₂ → ℝ → ℂ} {B : ℝ} (h : BilBound J₁ J₂ S₁ S₂ K B)
--       (hK : ∀ j₁ t₁ j₂ t₂, K j₁ t₁ j₂ t₂ = K' j₁ t₁ j₂ t₂) : BilBound J₁ J₂ S₁ S₂ K' B
--   ```
--
--   It is used in the proofs of `Young.Hybrid.bilBound_sep`, `Young.Hybrid.e1_family_bound`, `Young.Hybrid.e2_family_bound`.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `BilCalc`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/BilCalc.lean#L89-L93

import Definitions.hex_dd.hex_26.Def_Young_Hybrid_BilCalc
import Mathlib

open Finset MeasureTheory
open scoped ComplexConjugate
open Young
open Young.Hybrid
variable {ι ι₁ ι₂ : Type*}
variable {J₁ : Finset ι₁} {J₂ : Finset ι₂} {S₁ S₂ : Set ℝ}

theorem Young.Hybrid.BilBound.congr {K K' : ι₁ → ℝ → ι₂ → ℝ → ℂ} {B : ℝ} (h : BilBound J₁ J₂ S₁ S₂ K B)
    (hK : ∀ j₁ t₁ j₂ t₂, K j₁ t₁ j₂ t₂ = K' j₁ t₁ j₂ t₂) : BilBound J₁ J₂ S₁ S₂ K' B := by sorry
