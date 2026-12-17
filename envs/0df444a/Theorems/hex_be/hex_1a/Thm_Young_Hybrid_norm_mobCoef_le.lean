-- Prove2me | Theorems.hex_be.hex_1a.Thm_Young_Hybrid_norm_mobCoef_le
-- name    : Young.Hybrid.norm_mobCoef_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:44:28.039202+00:00
-- url     : https://prove2.me/theorems/be1ada12-f3ba-5b5b-aa5d-9105eff1d880
-- title:
--   Lemma norm_mobCoef_le (module DualMobius)
-- statement:
--   An auxiliary lemma of the formalisation, stated exactly by the Lean declaration below (no prose statement exists in the source; the formal statement is authoritative):
--
--   ```lean
--   theorem norm_mobCoef_le {q : ℕ} (χs : DirichletCharacter ℂ q) (u : ℝ) {M : ℕ} {t₁ t₂ : Finset ℕ}
--       (ht₁ : t₁ ⊆ M.primeFactors) (ht₂ : t₂ ⊆ M.primeFactors) :
--       ‖mobCoef χs u t₁ t₂‖ ≤ 1
--   ```
--
--   It is used in the proofs of `Young.Hybrid.norm_e2Int_le`.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `DualMobius`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/DualMobius.lean#L58-L76

import Definitions.hex_47.hex_ec.Def_Young_Hybrid_DualExpand
import Definitions.hex_26.hex_2b.Def_Young_Hybrid_DualMobius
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

set_option maxHeartbeats 1600000
open Complex MeasureTheory Finset
open Young
open Young.Hybrid

theorem Young.Hybrid.norm_mobCoef_le {q : ℕ} (χs : DirichletCharacter ℂ q) (u : ℝ) {M : ℕ} {t₁ t₂ : Finset ℕ}
    (ht₁ : t₁ ⊆ M.primeFactors) (ht₂ : t₂ ⊆ M.primeFactors) :
    ‖mobCoef χs u t₁ t₂‖ ≤ 1 := by sorry
