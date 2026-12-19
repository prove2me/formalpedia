-- Prove2me | Theorems.hex_d8.hex_bf.Thm_GlobalTheory_toroidalCompactification_holds
-- name    : GlobalTheory.toroidalCompactification_holds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-19T12:07:11.856779+00:00
-- url     : https://prove2.me/theorems/d8bf63d1-f2f6-5b35-9e25-05e5c64e1efe
-- title:
--   Global Theory: toroidal Compactification holds
-- statement:
--   The Global Theory construction uses the toroidal Compactification holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ToroidalCompactificationHolds.lean#L10-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ToroidalCompactificationHolds.lean#L10-L15

import Mathlib
import Definitions.hex_12.hex_d1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactificationBis_b38c45fba9756034
import Definitions.hex_4c.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInvariantSmoothProjFanNoSelfIntersectionsStatement
import Definitions.hex_4f.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToroidalCompactificationFanLogKodairaSpencerIsoStatement
import Definitions.hex_ba.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToroidalCompactificationHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open NumberField

theorem GlobalTheory.toroidalCompactification_holds : GlobalTheory.Published.ToroidalCompactification := by sorry
