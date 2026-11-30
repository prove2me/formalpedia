-- Prove2me | Theorems.hex_57.hex_67.Thm_GlobalTheory_LowestType_two_le_of_not_sameBlock
-- name    : GlobalTheory.LowestType.two_le_of_not_sameBlock
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:40:24.040787+00:00
-- url     : https://prove2.me/theorems/5767cf25-35c0-5b53-9af6-1d6346be97e8
-- title:
--   Lowest Type: two le of not same Block
-- statement:
--   The Lowest Type construction uses the two le of not same Block property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/EmbedsOfLowestType.lean#L10-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/EmbedsOfLowestType.lean#L10-L20

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_ee.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HighestWeightIsoOfEqualCasimirStatement
import Definitions.hex_8e.hex_55.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EmbedsOfLowestType
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible
open GlobalTheory GlobalTheory.LowestType

theorem GlobalTheory.LowestType.two_le_of_not_sameBlock {p q : ℕ} {a b : Ix p q} (h : ¬ sameBlock a b) : 2 ≤ p + q := by sorry
