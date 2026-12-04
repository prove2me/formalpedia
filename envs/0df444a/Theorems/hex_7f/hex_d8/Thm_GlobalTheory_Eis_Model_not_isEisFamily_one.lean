-- Prove2me | Theorems.hex_7f.hex_d8.Thm_GlobalTheory_Eis_Model_not_isEisFamily_one
-- name    : GlobalTheory.Eis.Model.not_isEisFamily_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:18:46.972994+00:00
-- url     : https://prove2.me/theorems/7fd8ae8f-1561-5084-9bed-a7c4fdcaf9a8
-- title:
--   Model: not is Eis Family one
-- statement:
--   The Model construction uses the not is Eis Family one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ExistsHaarZetaValueAt.lean#L107-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ExistsHaarZetaValueAt.lean#L107-L110

import Mathlib
import Definitions.hex_52.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EisValueAtIffEisPoleLE
import Definitions.hex_e7.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsHaarZetaValueAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Eis GlobalTheory.Eis.Model
open scoped NNReal ENNReal ComplexConjugate
open Filter Topology Set MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.Pj GlobalTheory.AutomorphicL2Unitary GlobalTheory.Doubling GlobalTheory.Cont
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (V : HSp D) (m : Measure (GA D V)) [m.IsHaarMeasure]
omit m

theorem GlobalTheory.Eis.Model.not_isEisFamily_one [Infinite (GQ V)] : ¬ IsEisFamily V fun _ _ => 1 := by sorry
