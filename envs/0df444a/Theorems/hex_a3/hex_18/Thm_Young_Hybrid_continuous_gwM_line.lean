-- Prove2me | Theorems.hex_a3.hex_18.Thm_Young_Hybrid_continuous_gwM_line
-- name    : Young.Hybrid.continuous_gwM_line
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:18:41.313222+00:00
-- url     : https://prove2.me/theorems/a318b341-3799-522e-b890-e4ff45845040
-- title:
--   Lemma continuous_gwM_line (module ElemSide)
-- statement:
--   An auxiliary lemma of the formalisation, stated exactly by the Lean declaration below (no prose statement exists in the source; the formal statement is authoritative):
--
--   ```lean
--   theorem continuous_gwM_line (σ : ℝ) : Continuous fun t : ℝ ↦ gwM (σ + t * I)
--   ```
--
--   It is used in the proofs of `Young.Hybrid.continuous_e2Int`, `Young.Hybrid.integrable_gwM_mul`, `Young.Hybrid.integrable_norm_gwM_pow`.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `ElemSide`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/ElemSide.lean#L71-L72

import Definitions.hex_64.hex_88.Def_Young_Hybrid_ElemMellin
import Definitions.hex_eb.hex_58.Def_Young_Hybrid_GammaFactor
import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Definitions.hex_9d.hex_4e.Def_Young_Hybrid_GaussWeight
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_e5.hex_2e.Def_Young_Hybrid_LFunGrowth
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Mathlib

open Finset Complex MeasureTheory
open Young
open Young.Hybrid

theorem Young.Hybrid.continuous_gwM_line (σ : ℝ) : Continuous fun t : ℝ ↦ gwM (σ + t * I) := by sorry
