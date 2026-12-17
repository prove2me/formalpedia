-- Prove2me | Theorems.hex_a9.hex_84.Thm_GlobalTheory_ConstLat_CramerFrame_LeftInverseFrame_leftInv_eq
-- name    : GlobalTheory.ConstLat.CramerFrame.LeftInverseFrame.leftInv_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T14:58:54.232693+00:00
-- url     : https://prove2.me/theorems/a9842fc5-e652-5ebc-b613-f6ad7ec4563c
-- title:
--   Left Inverse Frame: left Inv eq
-- statement:
--   The Left Inverse Frame construction uses the left Inv eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeftInverseRegularOfRegular.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeftInverseRegularOfRegular.lean#L15-L16

import Mathlib
import Definitions.hex_21.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNonarchimedeanW
import Definitions.hex_58.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullFrameRight
import Definitions.hex_fa.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FnEquivApply
import Definitions.hex_e0.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeftInverseRegularOfRegular
import Theorems.hex_89.hex_9d.Thm_GlobalTheory_JetSer_FrameChange_hMul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam.Pad GlobalTheory.TrivFlag GlobalTheory.WholeFlag GlobalTheory.ConstLat GlobalTheory.WholeFlag.Glue GlobalTheory.ConstLat.CramerFrame
open scoped Classical
open GlobalTheory GlobalTheory.ConstLat GlobalTheory.ConstLat.CramerFrame GlobalTheory.ConstLat.CramerFrame.LeftInverseFrame
local notation:70 A:70 " ⬝ₘ " B:71 => @HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid A B
variable {R : Type} [CommRing R] {g : ℕ}

theorem GlobalTheory.ConstLat.CramerFrame.LeftInverseFrame.leftInv_eq (U : Matrix (Fin (g + g)) (Fin g) R) (τ : Fin g → Fin (g + g)) :
    leftInv U τ = (rowSel τ ⬝ₘ U)⁻¹ ⬝ₘ (rowSel τ : Matrix (Fin g) (Fin (g + g)) R) := by sorry
