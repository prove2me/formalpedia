-- Prove2me | Theorems.hex_c8.hex_3d.Thm_Formalism_MainNotions_flipTwoThree_gauss_mass
-- name    : Formalism.MainNotions.flipTwoThree.gauss_mass
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T21:05:38.691349+00:00
-- url     : https://prove2.me/theorems/c83d84e6-11b1-53c9-80b0-2424da0015ab
-- title:
--   flip Two Three: gauss mass
-- statement:
--   The flip Two Three construction uses the gauss mass property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/IntegrableOfContinuousCircleMeasure.lean#L3024-L3029
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/IntegrableOfContinuousCircleMeasure.lean#L3024-L3029

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_6e.hex_44.Def_Formalism_GL3MeanSquares_TraceIntegralityResults
import Definitions.hex_76.hex_06.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegrableOfContinuousCircleMeasure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipTwoThree
open Formalism.BasicNotions NumberField MeasureTheory Complex

theorem Formalism.MainNotions.flipTwoThree.gauss_mass (ι : Type) [Fintype ι] (a : ι → ℝ) (ha : ∀ g, 0 < a g) :
    Integrable (fun w : ι → ℂ => ∏ g, Real.exp (-(a g * ‖w g‖ ^ 2))) volume ∧
    ∫ w : ι → ℂ, ∏ g, Real.exp (-(a g * ‖w g‖ ^ 2)) = ∏ g, ((a g)⁻¹ * Real.pi) := by sorry
