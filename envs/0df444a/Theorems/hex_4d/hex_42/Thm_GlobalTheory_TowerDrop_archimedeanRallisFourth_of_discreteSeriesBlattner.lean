-- Prove2me | Theorems.hex_4d.hex_42.Thm_GlobalTheory_TowerDrop_archimedeanRallisFourth_of_discreteSeriesBlattner
-- name    : GlobalTheory.TowerDrop.archimedeanRallisFourth_of_discreteSeriesBlattner
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T13:47:20.306093+00:00
-- url     : https://prove2.me/theorems/4d42eb33-cad2-5ff3-9adf-aa1da71c182b
-- title:
--   Tower Drop: archimedean Rallis Fourth of discrete Series Blattner
-- statement:
--   The Tower Drop construction uses the archimedean Rallis Fourth of discrete Series Blattner property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NoThetaLiftDiscreteSeriesSmallerTowerMember.lean#L12-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NoThetaLiftDiscreteSeriesSmallerTowerMember.lean#L12-L29

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_96.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NoThetaTensorIntertwinerLowerTowerMembers
import Definitions.hex_ea.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowestKTypesJointShapeBlockUnitaryStatement
import Definitions.hex_66.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowestKTypesJointShapeBlockInUnitarySStatement
import Definitions.hex_99.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowestTypeNotJointShapeSmallerPairsStatement
import Definitions.hex_b4.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NoThetaLiftDiscreteSeriesSmallerTowerMember
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible
open GlobalTheory GlobalTheory.TowerDrop

theorem GlobalTheory.TowerDrop.archimedeanRallisFourth_of_discreteSeriesBlattner : ∀ X : ProvA, admH1 X → admH2 X → DiscreteSeriesBlattner X → admQ5 X → ArchimedeanRallisFourth X := by sorry
