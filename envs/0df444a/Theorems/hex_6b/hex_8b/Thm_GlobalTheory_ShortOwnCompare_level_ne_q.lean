-- Prove2me | Theorems.hex_6b.hex_8b.Thm_GlobalTheory_ShortOwnCompare_level_ne_q
-- name    : GlobalTheory.ShortOwnCompare.level_ne_q
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T05:52:57.982841+00:00
-- url     : https://prove2.me/theorems/6b8bfe5f-496e-5cec-81e2-f737508f5861
-- title:
--   Short Own Compare: level ne q
-- statement:
--   The Short Own Compare construction uses the level ne q property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/LevelNeQ.lean#L15-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/LevelNeQ.lean#L15-L23

import Mathlib
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_e3.hex_cf.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_ShortPlace
import Definitions.hex_66.hex_c5.Def_Development_AbelianVarietyTheory_BlockTheory_GoodPlaces_ShortAtLevelPrime
import Definitions.hex_a7.hex_49.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_OwnPrimeIntegralOfBqd
import Definitions.hex_60.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_LevelNeQ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ShortOwnCompare
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.ShortPlaceDegreesAtLevelPrime ReciprocityTheory.ChartRestriction.G.PullbackSections
variable {D : D7}

theorem GlobalTheory.ShortOwnCompare.level_ne_q (D : D7) (i : Fin 2) : D.host.g i ≠ D.host.q := by sorry
