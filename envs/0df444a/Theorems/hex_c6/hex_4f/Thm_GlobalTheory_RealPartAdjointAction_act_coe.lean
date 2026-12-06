-- Prove2me | Theorems.hex_c6.hex_4f.Thm_GlobalTheory_RealPartAdjointAction_act_coe
-- name    : GlobalTheory.RealPartAdjointAction.act_coe
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-05T19:12:15.66248+00:00
-- url     : https://prove2.me/theorems/c64f3d74-53c8-5604-bb5c-c5a55dd28fd5
-- title:
--   Real Part Adjoint Action: act coe
-- statement:
--   The Real Part Adjoint Action construction uses the act coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ReAddIm.lean#L119-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ReAddIm.lean#L119-L119

import Mathlib
import Definitions.hex_e8.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_L2UnitaryRepresentationData
import Definitions.hex_54.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ReAddIm
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions.TH Matrix
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.RealPartAdjointAction
variable {r s : ℕ}
variable {W U I : Type} [AddCommGroup W] [Module ℂ W] [NormedAddCommGroup U] [InnerProductSpace ℂ U]
  (a : Mat r s →ₗ[ℂ] Module.End ℂ W) (b : Mat r s → Module.End ℂ U) (j : I → W →ₗ[ℂ] U)
variable {a b j}

theorem GlobalTheory.RealPartAdjointAction.act_coe (h : Eqv a b j) (Z : Mat r s) (y : Sp j) : (act h Z y : U) = cx b Z y := by sorry
