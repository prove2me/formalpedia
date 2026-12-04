-- Prove2me | Theorems.hex_96.hex_a0.Thm_GlobalTheory_HeckeParts_dcOp_comm_of_commute
-- name    : GlobalTheory.HeckeParts.dcOp_comm_of_commute
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T02:23:25.737088+00:00
-- url     : https://prove2.me/theorems/96a0b319-c145-52e7-8c63-25cf0d494966
-- title:
--   Hecke Parts: dc Op comm of commute
-- statement:
--   The Hecke Parts construction uses the dc Op comm of commute property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DcOpCommOfCommute.lean#L71-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DcOpCommOfCommute.lean#L71-L77

import Mathlib
import Definitions.hex_a3.hex_05.Def_Formalism_LocalToGlobal_IndefiniteReal_Bridge
import Definitions.hex_38.hex_98.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsDCOfMemDoubleCoset
import Definitions.hex_41.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsAntiInvolutionOfChars
import Definitions.hex_12.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormalFamilyOrthogonalDecomposition
import Definitions.hex_03.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DcOpCommOfCommute
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.IndefR.Bridge Formalism.L2.Col
open GlobalTheory GlobalTheory.HeckeParts
variable {G : Type} [Group G] {J Q L : Subgroup G}

theorem GlobalTheory.HeckeParts.dcOp_comm_of_commute {A B : Finset G} (h : ∀ a ∈ A, ∀ b ∈ B, Commute a b) (F : G → ℂ) :
    dcOp A (dcOp B F) = dcOp B (dcOp A F) := by sorry
