-- Prove2me | Theorems.hex_ad.hex_01.Thm_GlobalTheory_Honda_TwistedDivision_norm_sub_le_max_of_ultrametric_field
-- name    : GlobalTheory.Honda.TwistedDivision.norm_sub_le_max_of_ultrametric_field
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T08:33:08.762535+00:00
-- url     : https://prove2.me/theorems/ad01c7c3-2d70-4089-93bb-19686253fa50
-- title:
--   Twisted Division: norm sub le max of ultrametric field
-- statement:
--   The Twisted Division construction uses the norm sub le max of ultrametric field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/NormSubLeMaxOfUltrametricField.lean#L10-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/NormSubLeMaxOfUltrametricField.lean#L10-L12

import Mathlib
import Definitions.hex_71.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EndOmega
import Definitions.hex_47.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NormSubLeMaxOfUltrametricField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Honda GlobalTheory.Honda.TwistedDivision
variable {K : Type} [NormedField K]

theorem GlobalTheory.Honda.TwistedDivision.norm_sub_le_max_of_ultrametric_field [IsUltrametricDist K] (x y : K) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by sorry
