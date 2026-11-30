-- Prove2me | Theorems.hex_84.hex_b6.Thm_GlobalTheory_FloorTelescope_sum_Icc_sub
-- name    : GlobalTheory.FloorTelescope.sum_Icc_sub
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T15:53:21.875242+00:00
-- url     : https://prove2.me/theorems/84b6bd0a-41fc-5b80-9705-d650925fd264
-- title:
--   Floor Telescope: sum Icc sub
-- statement:
--   The Floor Telescope construction uses the sum Icc sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TendstoSumIccPeriodicMulInvFloorDiv.lean#L10-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TendstoSumIccPeriodicMulInvFloorDiv.lean#L10-L25

import Mathlib
import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_ff.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TendstoSumIccPeriodicMulInvFloorDiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane Complex MeasureTheory CongruenceSubgroup GlobalTheory.EisM UpperTheory.V.Af Filter Topology
open scoped MatrixGroups Real ComplexConjugate Manifold ModularForm
open GlobalTheory GlobalTheory.FloorTelescope

theorem GlobalTheory.FloorTelescope.sum_Icc_sub (G : ℤ → ℂ) (R : ℕ) :
    ∑ d ∈ Finset.Icc (-(R:ℤ)) R, (G (d+1) - G d) = G ((R:ℤ)+1) - G (-(R:ℤ)) := by sorry
