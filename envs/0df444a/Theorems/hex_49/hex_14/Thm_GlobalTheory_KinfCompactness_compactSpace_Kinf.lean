-- Prove2me | Theorems.hex_49.hex_14.Thm_GlobalTheory_KinfCompactness_compactSpace_Kinf
-- name    : GlobalTheory.KinfCompactness.compactSpace_Kinf
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T15:06:32.91793+00:00
-- url     : https://prove2.me/theorems/49141b6a-201f-581a-b470-059abe2804cf
-- title:
--   Kinf Compactness: compact Space Kinf
-- statement:
--   The Kinf Compactness construction uses the compact Space Kinf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CompactSpaceMaximalCompactUnitaryInfinite.lean#L25-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CompactSpaceMaximalCompactUnitaryInfinite.lean#L25-L34

import Mathlib
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_6b.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CompactSpaceMaximalCompactUnitaryInfinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CuspRep
open GlobalTheory GlobalTheory.KinfCompactness

theorem GlobalTheory.KinfCompactness.compactSpace_Kinf (E : Type) [Field E] (a : ℕ) : CompactSpace (Kinf E a) := by sorry
