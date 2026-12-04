-- Prove2me | Theorems.hex_77.hex_9d.Thm_GlobalTheory_Eis_Model_exists_not_zetaValueAt
-- name    : GlobalTheory.Eis.Model.exists_not_zetaValueAt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:18:23.034543+00:00
-- url     : https://prove2.me/theorems/779dcfcf-59b6-54fb-a37b-dda7a0e5a348
-- title:
--   Model: exists not zeta Value At
-- statement:
--   The Model construction uses the exists not zeta Value At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ExistsHaarZetaValueAt.lean#L78-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ExistsHaarZetaValueAt.lean#L78-L96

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

theorem GlobalTheory.Eis.Model.exists_not_zetaValueAt : ∃ Φ, IsZetaFamily V 1 m Φ 1 1 ∧ ∀ s₀ c, ¬ ZetaValueAt V 1 m Φ 1 1 s₀ c := by sorry
