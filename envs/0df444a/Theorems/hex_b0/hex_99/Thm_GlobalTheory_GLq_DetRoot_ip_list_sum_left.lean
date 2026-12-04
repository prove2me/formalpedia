-- Prove2me | Theorems.hex_b0.hex_99.Thm_GlobalTheory_GLq_DetRoot_ip_list_sum_left
-- name    : GlobalTheory.GLq.DetRoot.ip_list_sum_left
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T01:53:48.246842+00:00
-- url     : https://prove2.me/theorems/b0993276-d908-540e-9206-e3c89e0fb037
-- title:
--   Det Root: ip list sum left
-- statement:
--   The Det Root construction uses the ip list sum left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DetCharacterLabelRootOfHarishChandraConstituent.lean#L18-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DetCharacterLabelRootOfHarishChandraConstituent.lean#L18-L25

import Mathlib
import Definitions.hex_b5.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SeriesKillsAvg
import Definitions.hex_7f.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraSeriesLabelMulOfConstituent
import Definitions.hex_be.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCuspidalListHarishChandraPairingNeZero
import Definitions.hex_66.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharacterPairingHarishChandraCuspidalMackey
import Definitions.hex_da.hex_10.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DetCharacterIrreducibleLabel
import Definitions.hex_35.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DetCharacterLabelRootOfHarishChandraConstituent
import Theorems.hex_e9.hex_b8.Thm_GlobalTheory_CharDec_ip_list_sum_left

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.GLq GlobalTheory.MirAvg Polynomial
noncomputable section
open GlobalTheory GlobalTheory.GLq GlobalTheory.GLq.DetRoot
open scoped Classical
variable {g : ℕ} [Fact g.Prime]

theorem GlobalTheory.GLq.DetRoot.ip_list_sum_left {G : Type} [Group G] [Fintype G] (L : List (G → ℂ)) (B : G → ℂ) :
    ip L.sum B = (L.map fun ρ => ip ρ B).sum := by sorry
