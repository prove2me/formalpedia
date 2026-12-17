-- Prove2me | Theorems.hex_8c.hex_0f.Thm_Young_Hybrid_pairAvg_eq_X
-- name    : Young.Hybrid.pairAvg_eq_X
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:20:04.714617+00:00
-- url     : https://prove2.me/theorems/8c0fcd39-d867-5c93-b0c9-51a15529a740
-- title:
--   Lemma pairAvg_eq_X (module PairAvgBound)
-- statement:
--   An auxiliary lemma of the formalisation, stated exactly by the Lean declaration below (no prose statement exists in the source; the formal statement is authoritative):
--
--   ```lean
--   theorem pairAvg_eq_X {R : ℕ} [NeZero R]
--       (H : DirichletCharacter ℂ R → DirichletCharacter ℂ R → ℂ) {r' : ℕ} (hr : r' ∣ R) :
--       haveI := neZero_of_dvd hr
--       pairAvg H r' hr = pairAvgX fun γ ψ₁ ψ₂ ↦ H (γ * changeLevel hr ψ₁) (γ * changeLevel hr ψ₂)
--   ```
--
--   It is used in the proofs of `Young.Hybrid.config_bound`.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `PairAvgBound`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/PairAvgBound.lean#L97-L101

import Definitions.hex_11.hex_ba.Def_Young_Hybrid_CharPairs
import Definitions.hex_f9.hex_a1.Def_Young_Hybrid_PairAvgBound
import Definitions.hex_40.hex_81.Def_Young_Hybrid_PrimDetect
import Mathlib

open Finset DirichletCharacter
open scoped ComplexConjugate
open Young
open Young.Hybrid

theorem Young.Hybrid.pairAvg_eq_X {R : ℕ} [NeZero R]
    (H : DirichletCharacter ℂ R → DirichletCharacter ℂ R → ℂ) {r' : ℕ} (hr : r' ∣ R) :
    haveI := neZero_of_dvd hr
    pairAvg H r' hr = pairAvgX fun γ ψ₁ ψ₂ ↦ H (γ * changeLevel hr ψ₁) (γ * changeLevel hr ψ₂) := by sorry
