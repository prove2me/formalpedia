-- Prove2me | Theorems.hex_c8.hex_84.Thm_GlobalTheory_LowTypeRestriction_garding_translate
-- name    : GlobalTheory.LowTypeRestriction.garding_translate
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T11:32:45.308313+00:00
-- url     : https://prove2.me/theorems/c884e516-78b1-50bd-87b8-75f8396f8862
-- title:
--   Low Type Restriction: garding translate
-- statement:
--   The Low Type Restriction construction uses the garding translate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSmoothVecLowKSub.lean#L134-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSmoothVecLowKSub.lean#L134-L148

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

theorem GlobalTheory.LowTypeRestriction.garding_translate [CompleteSpace H] (hσ : IsURepOn (UJset ε) σ) (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) (w : H) {x y : Matrix (Fin n) (Fin n) ℂ} (hx : x ∈ UJset ε) (hyx : y * x = 1) :
    σ x (garding hσ hφ hφc w)
      = ∫ g : Formalism.REAL.UJ ε, φ (y * umat g) • σ (umat g) w ∂(Formalism.REAL.muG ε) := by sorry
