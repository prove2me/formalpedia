-- Prove2me | Theorems.hex_d3.hex_12.Thm_GlobalTheory_T_levelPrimeData_ok_of_trueColumnChoices
-- name    : GlobalTheory.T.levelPrimeData_ok_of_trueColumnChoices
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T13:45:02.075511+00:00
-- url     : https://prove2.me/theorems/d3129565-12db-54f8-946b-0af01d3b848c
-- title:
--   T: level Prime Data ok of true Column Choices
-- statement:
--   The T construction uses the level Prime Data ok of true Column Choices property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LevelPrimeDataOkOfTrueColumnChoicesStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LevelPrimeDataOkOfTrueColumnChoicesStatement.lean#L7-L8

import Mathlib
import Definitions.hex_7b.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelPrimeDataOkOfTrueColumnChoices
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_4d.hex_39.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelPrimeDataOkOfTrueColumnChoicesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.levelPrimeData_ok_of_trueColumnChoices : ∀ {B : Base} {X : PreX B.toPre} (I : TC B X), I.Ok → ∀ u a, (I.atIn u a).Ok := by sorry
