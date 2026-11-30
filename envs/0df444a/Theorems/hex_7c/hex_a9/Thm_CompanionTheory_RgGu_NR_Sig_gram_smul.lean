-- Prove2me | Theorems.hex_7c.hex_a9.Thm_CompanionTheory_RgGu_NR_Sig_gram_smul
-- name    : CompanionTheory.RgGu.NR.Sig.gram_smul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T14:36:32.927328+00:00
-- url     : https://prove2.me/theorems/7ca993f2-8fa0-583f-827a-3dfa276c0548
-- title:
--   Sig: gram smul
-- statement:
--   The Sig construction uses the gram smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/GeneralUnitaryRepresentations/ArchimedeanJacquetSegments/PosMkIff.lean#L74-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/GeneralUnitaryRepresentations/ArchimedeanJacquetSegments/PosMkIff.lean#L74-L76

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

theorem CompanionTheory.RgGu.NR.Sig.gram_smul (c : ℂ) (B : Sq W) : gram (c • B) = c • gram B := by sorry
