-- Prove2me | Theorems.hex_62.hex_c4.Thm_Young_Hybrid_norm_pairCoef_le
-- name    : Young.Hybrid.norm_pairCoef_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:21:18.285545+00:00
-- url     : https://prove2.me/theorems/62c40913-c00a-575c-90d6-c10cfc103c99
-- title:
--   Lemma norm_pairCoef_le (module FEPair)
-- statement:
--   An auxiliary lemma of the formalisation, stated exactly by the Lean declaration below (no prose statement exists in the source; the formal statement is authoritative):
--
--   ```lean
--   theorem norm_pairCoef_le {M : ℕ} (χ : DirichletCharacter ℂ M) (u : ℝ) (i : ℕ × ℕ) :
--       ‖pairCoef χ u i‖ ≤ 1
--   ```
--
--   It is used in the proofs of `Young.Hybrid.norm_e2Int_le`, `Young.Hybrid.pairKernel_mellin`, `Young.Hybrid.summable_norm_pairCoef_cop`.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `FEPair`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/FEPair.lean#L42-L50

import Definitions.hex_64.hex_88.Def_Young_Hybrid_ElemMellin
import Definitions.hex_31.hex_e1.Def_Young_Hybrid_FEPair
import Definitions.hex_eb.hex_58.Def_Young_Hybrid_GammaFactor
import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Definitions.hex_9d.hex_4e.Def_Young_Hybrid_GaussWeight
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_e5.hex_2e.Def_Young_Hybrid_LFunGrowth
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Mathlib

open Complex MeasureTheory
open Young
open Young.Hybrid

theorem Young.Hybrid.norm_pairCoef_le {M : ℕ} (χ : DirichletCharacter ℂ M) (u : ℝ) (i : ℕ × ℕ) :
    ‖pairCoef χ u i‖ ≤ 1 := by sorry
