-- Prove2me | Theorems.hex_79.hex_0b.Thm_Young_Hybrid_differentiable_eulerFac
-- name    : Young.Hybrid.differentiable_eulerFac
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:37:22.582712+00:00
-- url     : https://prove2.me/theorems/790b22a4-d8f5-51e3-8f85-7fbc8179f8fc
-- title:
--   Lemma differentiable_eulerFac (module DualShift)
-- statement:
--   An auxiliary lemma of the formalisation, stated exactly by the Lean declaration below (no prose statement exists in the source; the formal statement is authoritative):
--
--   ```lean
--   theorem differentiable_eulerFac {q : ℕ} (M : ℕ) (χs : DirichletCharacter ℂ q) :
--       Differentiable ℂ (eulerFac M χs)
--   ```
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `DualShift`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/DualShift.lean#L41-L49

import Definitions.hex_47.hex_ec.Def_Young_Hybrid_DualExpand
import Definitions.hex_9f.hex_8c.Def_Young_Hybrid_DualShift
import Definitions.hex_d8.hex_6e.Def_Young_Hybrid_DualSum
import Definitions.hex_64.hex_88.Def_Young_Hybrid_ElemMellin
import Definitions.hex_31.hex_e1.Def_Young_Hybrid_FEPair
import Definitions.hex_94.hex_be.Def_Young_Hybrid_GammaDeriv
import Definitions.hex_eb.hex_58.Def_Young_Hybrid_GammaFactor
import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Definitions.hex_9d.hex_4e.Def_Young_Hybrid_GaussWeight
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_e5.hex_2e.Def_Young_Hybrid_LFunGrowth
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Mathlib

open Complex MeasureTheory Finset
open Young
open Young.Hybrid

theorem Young.Hybrid.differentiable_eulerFac {q : ℕ} (M : ℕ) (χs : DirichletCharacter ℂ q) :
    Differentiable ℂ (eulerFac M χs) := by sorry
