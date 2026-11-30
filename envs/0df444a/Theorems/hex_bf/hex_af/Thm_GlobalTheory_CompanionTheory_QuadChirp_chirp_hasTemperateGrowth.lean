-- Prove2me | Theorems.hex_bf.hex_af.Thm_GlobalTheory_CompanionTheory_QuadChirp_chirp_hasTemperateGrowth
-- name    : GlobalTheory.CompanionTheory.QuadChirp.chirp_hasTemperateGrowth
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-24T11:55:56.59118+00:00
-- url     : https://prove2.me/theorems/bfafdf8d-37f6-4bfb-89bd-eff16362177d
-- title:
--   Quad Chirp: chirp has Temperate Growth
-- statement:
--   The Quad Chirp construction uses the chirp has Temperate Growth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SchwartzQuadraticPhaseMultiplication.lean#L42-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SchwartzQuadraticPhaseMultiplication.lean#L42-L58

import Mathlib
import Definitions.hex_65.hex_fd.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_MetaplecticRepresentation
import Definitions.hex_79.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzQuadraticPhaseMultiplication
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix SchwartzMap ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.QuadChirp

theorem GlobalTheory.CompanionTheory.QuadChirp.chirp_hasTemperateGrowth {m n : ℕ} (k : ℝ) (b : Matrix (Fin n) (Fin n) ℂ) (hb : bᴴ = b) :
    Function.HasTemperateGrowth (fun u : Fin m → Fin n → ℂ =>
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) *
        Matrix.trace (b * ((Matrix.of u)ᴴ * Matrix.of u)))) := by sorry
