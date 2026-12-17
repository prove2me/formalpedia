-- Prove2me | Theorems.hex_a2.hex_f5.Thm_GlobalTheory_T_smooth_green_potential_weight
-- name    : GlobalTheory.T.smooth_green_potential_weight
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T14:41:49.000573+00:00
-- url     : https://prove2.me/theorems/a2f575e8-c6c6-5c67-9a0c-61b25ed5182f
-- title:
--   T: smooth green potential weight
-- statement:
--   The T construction uses the smooth green potential weight property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothGreenPotentialWeightStatement.lean#L8-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothGreenPotentialWeightStatement.lean#L8-L10

import Mathlib
import Definitions.hex_14.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothGreenPotentialWeight
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_5a.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothGreenPotentialWeightStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.smooth_green_potential_weight : Hypotheses2 → HypothesesH → OnObj fun _ O _ T _ _ => ∀ c, ∀ R : ℝ, Real.exp 2 ≤ R → ∀ w : Wt O.Y,
    (T.M c).Smooth ((T.F c).phR R w) := by sorry
