-- Prove2me | Theorems.hex_50.hex_79.Thm_GlobalTheory_RealUnipFrame_mem_span_image_mulVec
-- name    : GlobalTheory.RealUnipFrame.mem_span_image_mulVec
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T19:06:41.551696+00:00
-- url     : https://prove2.me/theorems/50795677-e71e-50b0-a6b9-2a76c2a15ced
-- title:
--   Real Unip Frame: mem span image mul Vec
-- statement:
--   The Real Unip Frame construction uses the mem span image mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IsFlagUnipotentRealPlaceIffFrameUnipotentRadical.lean#L30-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IsFlagUnipotentRealPlaceIffFrameUnipotentRadical.lean#L30-L44

import Mathlib
import Definitions.hex_c7.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BesselCharacterGenericCharacterLaws
import Definitions.hex_51.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_HidaSetting
import Definitions.hex_d5.hex_44.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeUnipRad
import Definitions.hex_c7.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsFlagUnipotentRealPlaceIffFrameUnipotentRadical
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.RealUnipFrame
variable {n ρ : ℕ}

theorem GlobalTheory.RealUnipFrame.mem_span_image_mulVec (Q P : Matrix (Fin n) (Fin n) ℂ) (hPQ : P * Q = 1) (g : Fin ρ → Fin n → ℂ)
    (S : Set (Fin ρ)) (w : Fin n → ℂ) :
    Q *ᵥ w ∈ Submodule.span ℂ ((fun b => Q *ᵥ g b) '' S) ↔ w ∈ Submodule.span ℂ (g '' S) := by sorry
