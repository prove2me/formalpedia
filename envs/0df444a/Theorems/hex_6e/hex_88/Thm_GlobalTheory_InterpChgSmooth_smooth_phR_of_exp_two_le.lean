-- Prove2me | Theorems.hex_6e.hex_88.Thm_GlobalTheory_InterpChgSmooth_smooth_phR_of_exp_two_le
-- name    : GlobalTheory.InterpChgSmooth.smooth_phR_of_exp_two_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:36:58.070489+00:00
-- url     : https://prove2.me/theorems/6e88b8e9-c1f5-50e4-874b-1ba87cc46c13
-- title:
--   Interp Chg Smooth: smooth ph R of exp two le
-- statement:
--   The Interp Chg Smooth construction uses the smooth ph R of exp two le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothGreenPotentialWeight.lean#L10-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothGreenPotentialWeight.lean#L10-L16

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_d0.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TruncatedPotentialSmooth
import Definitions.hex_14.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothGreenPotentialWeight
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
set_option autoImplicit false

theorem GlobalTheory.InterpChgSmooth.smooth_phR_of_exp_two_le : Hypotheses2 → HypothesesH → OnObj fun _ O _ T _ _ =>
    ∀ c, ∀ R : ℝ, Real.exp 2 ≤ R → ∀ w : Wt O.Y, (T.M c).Smooth ((T.F c).phR R w) := by sorry
