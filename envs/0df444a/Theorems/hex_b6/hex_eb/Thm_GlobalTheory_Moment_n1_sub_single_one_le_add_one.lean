-- Prove2me | Theorems.hex_b6.hex_eb.Thm_GlobalTheory_Moment_n1_sub_single_one_le_add_one
-- name    : GlobalTheory.Moment.n1_sub_single_one_le_add_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T18:11:38.332493+00:00
-- url     : https://prove2.me/theorems/b6ebf092-dae5-5abe-8b3b-def3fdefbc09
-- title:
--   Moment: n1 sub single one le add one
-- statement:
--   The Moment construction uses the n1 sub single one le add one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/FamilySetupCayleyRecursion.lean#L11-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/FamilySetupCayleyRecursion.lean#L11-L22

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_52.hex_79.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FamilySetupCayleyMomentStatement
import Definitions.hex_9a.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FamilySetupBesselGrowthStatement
import Definitions.hex_87.hex_71.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FamilySetupCayleyRecursion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Moment

theorem GlobalTheory.Moment.n1_sub_single_one_le_add_one {n : ℕ} (ν : Fin n → ℤ) (s : Fin n) :
    n1 (ν - Pi.single s 1) ≤ n1 ν + 1 := by sorry
