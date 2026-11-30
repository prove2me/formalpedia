-- Prove2me | Theorems.hex_d2.hex_ce.Thm_GlobalTheory_PlaneSplit_isLattice_of
-- name    : GlobalTheory.PlaneSplit.isLattice_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:16:21.228553+00:00
-- url     : https://prove2.me/theorems/d2ce1c6e-670c-5808-a9e8-c6951ae81d53
-- title:
--   Plane Split: is Lattice of
-- statement:
--   The Plane Split construction uses the is Lattice of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DefiniteUnimodularPlaneSplitAlongVector.lean#L174-L182
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DefiniteUnimodularPlaneSplitAlongVector.lean#L174-L182

import Mathlib
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_71.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DefiniteUnimodularPlaneSplitAlongVector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
open GlobalTheory GlobalTheory.PlaneSplit
variable {E : Type} [Field E] [NumberField E] [StarRing E]
omit [StarRing E]

theorem GlobalTheory.PlaneSplit.isLattice_of (N : Submodule (𝓞 E) E) (hfg : N.FG) (hne : N ≠ ⊥) : Submodule.IsLattice E N := by sorry
