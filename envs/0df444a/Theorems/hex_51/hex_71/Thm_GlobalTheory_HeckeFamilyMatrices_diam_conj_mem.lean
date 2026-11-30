-- Prove2me | Theorems.hex_51.hex_71.Thm_GlobalTheory_HeckeFamilyMatrices_diam_conj_mem
-- name    : GlobalTheory.HeckeFamilyMatrices.diam_conj_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T16:08:13.674032+00:00
-- url     : https://prove2.me/theorems/5171cc92-f333-52e4-978e-fdfd1ffe2924
-- title:
--   Hecke Family Matrices: diam conj mem
-- statement:
--   The Hecke Family Matrices construction uses the diam conj mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DiamondMatrixNormalizesGammaOneGammaZeroLevel.lean#L8-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DiamondMatrixNormalizesGammaOneGammaZeroLevel.lean#L8-L44

import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_7a.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiamondMatrixNormalizesGammaOneGammaZeroLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HeckeFamilyMatrices Polynomial UpperHalfPlane
open scoped MatrixGroups ModularForm
open scoped Manifold
open GlobalTheory GlobalTheory.HeckeFamilyMatrices

theorem GlobalTheory.HeckeFamilyMatrices.diam_conj_mem (N l : ℕ) (d : ZMod N) (σ : SL(2, ℤ)) (hσ : IsDiam N l d σ) (γ : SL(2, ℤ))
    (hγ : γ ∈ Lev N l) : σ * γ * σ⁻¹ ∈ Lev N l := by sorry
