-- Prove2me | Theorems.hex_8f.hex_d3.Thm_GlobalTheory_RealUnipFrame_perp_mulVec
-- name    : GlobalTheory.RealUnipFrame.perp_mulVec
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T19:06:38.656728+00:00
-- url     : https://prove2.me/theorems/8fd3acf2-8512-5035-8a85-f59bd4596025
-- title:
--   Real Unip Frame: perp mul Vec
-- statement:
--   The Real Unip Frame construction uses the perp mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IsFlagUnipotentRealPlaceIffFrameUnipotentRadical.lean#L148-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IsFlagUnipotentRealPlaceIffFrameUnipotentRadical.lean#L148-L158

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
open Formalism.L2.SG.HidaSetting
variable {n ρ : ℕ}

theorem GlobalTheory.RealUnipFrame.perp_mulVec (I : Formalism.MainNotions.S.AutInst) (v : InfinitePlace I.F) (x : Fin ρ → Fin I.n → I.E) (c : Fin ρ → I.E)
    (y : Fin I.n → ℂ) :
    (Formalism.UG.cT (starRingEnd I.E) (Matrix.of fun k a => c a * x a k) * I.J).map (I.φ v) *ᵥ y =
      fun a => starRingEnd ℂ (I.φ v (c a)) * (star (fun i => I.φ v (x a i)) ⬝ᵥ (I.J.map (I.φ v) *ᵥ y)) := by sorry
