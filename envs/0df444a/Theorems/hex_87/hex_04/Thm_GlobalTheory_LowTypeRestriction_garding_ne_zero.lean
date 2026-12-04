-- Prove2me | Theorems.hex_87.hex_04.Thm_GlobalTheory_LowTypeRestriction_garding_ne_zero
-- name    : GlobalTheory.LowTypeRestriction.garding_ne_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T11:46:24.87934+00:00
-- url     : https://prove2.me/theorems/8704055b-61b6-5295-9c29-e4cf01500bf9
-- title:
--   Low Type Restriction: garding ne zero
-- statement:
--   The Low Type Restriction construction uses the garding ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSmoothVecLowKSub.lean#L105-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSmoothVecLowKSub.lean#L105-L132

import Mathlib
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_64.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ModularCharacterEqOneOnExpHermitian
import Definitions.hex_be.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffSetIntegralNat
import Definitions.hex_e2.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsKTypeOfMap
import Definitions.hex_ff.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmoothVecLowKSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ContDiff Topology
open GlobalTheory GlobalTheory.LowTypeRestriction
open Formalism.MainNotions.S GlobalTheory.GardingVec
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {φ : Matrix (Fin n) (Fin n) ℂ → ℝ}

theorem GlobalTheory.LowTypeRestriction.garding_ne_zero [CompleteSpace H] (hσ : IsURepOn (UJset ε) σ) (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) (hφ0 : ∀ y, 0 ≤ φ y) (hφ1 : φ 1 = 1) {w : H} (hw : w ≠ 0)
    (hs : ∀ g ∈ UJset ε, φ g ≠ 0 → ‖σ g w - w‖ < ‖w‖ / 2) : garding hσ hφ hφc w ≠ 0 := by sorry
