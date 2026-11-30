-- Prove2me | Theorems.hex_a2.hex_64.Thm_CompanionTheory_RgGu_NR_Sig_normalize
-- name    : CompanionTheory.RgGu.NR.Sig.normalize
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T14:46:30.751832+00:00
-- url     : https://prove2.me/theorems/a2649fdf-702a-4ca2-b770-33f610a5e6be
-- title:
--   Sig: normalize
-- statement:
--   The Sig construction uses the normalize property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/GeneralUnitaryRepresentations/ArchimedeanJacquetSegments/PosMkIff.lean#L269-L279
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/GeneralUnitaryRepresentations/ArchimedeanJacquetSegments/PosMkIff.lean#L269-L279

import Definitions.hex_fd.hex_c4.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_Complementary
import Definitions.hex_2a.hex_3f.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_PosMkIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter Topology Module
open CompanionTheory CompanionTheory.RgGu CompanionTheory.RgGu.NR CompanionTheory.RgGu.NR.Sig
variable {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
variable {I : Type} {ι : I → I} {T : I → Module.End ℂ W}

theorem CompanionTheory.RgGu.NR.Sig.normalize (B : Sq W) (hB : B ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ‖gram ((r : ℂ) • B)‖ = 1 := by sorry
