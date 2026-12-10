-- Prove2me | Theorems.hex_d4.hex_0f.Thm_GlobalTheory_abelianDualCrystal_of_dual_of_smoothLift
-- name    : GlobalTheory.abelianDualCrystal_of_dual_of_smoothLift
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T10:15:33.302647+00:00
-- url     : https://prove2.me/theorems/d40fd802-5a85-5b45-8a4f-9966784fb379
-- title:
--   Global Theory: abelian Dual Crystal of dual of smooth Lift
-- statement:
--   The Global Theory construction uses the abelian Dual Crystal of dual of smooth Lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianDualCrystalOfHyp.lean#L8-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianDualCrystalOfHyp.lean#L8-L10

import Mathlib
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_9d.hex_9e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__BijectiveCechDeRhamComparisonDegreeOne_e66aab1df6bb4c3a
import Definitions.hex_16.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystallineEqDeRhamOfSmoothLiftComparisonStatement
import Definitions.hex_7e.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianDualCrystalOfHyp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory

theorem GlobalTheory.abelianDualCrystal_of_dual_of_smoothLift :
    GlobalTheory.Published.DualAbelianScheme → GlobalTheory.Published.CrystallineSmoothLift → GlobalTheory.Published.AbelianDualCrystal := by sorry
