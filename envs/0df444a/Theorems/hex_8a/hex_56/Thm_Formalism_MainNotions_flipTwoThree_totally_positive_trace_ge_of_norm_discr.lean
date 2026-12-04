-- Prove2me | Theorems.hex_8a.hex_56.Thm_Formalism_MainNotions_flipTwoThree_totally_positive_trace_ge_of_norm_discr
-- name    : Formalism.MainNotions.flipTwoThree.totally_positive_trace_ge_of_norm_discr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T10:26:15.066159+00:00
-- url     : https://prove2.me/theorems/8a56a48e-e628-5f11-bb26-68f4d1fb6bdc
-- title:
--   flip Two Three: totally positive trace ge of norm discr
-- statement:
--   The flip Two Three construction uses the totally positive trace ge of norm discr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/TotallyPositiveTraceGeOfNormDiscr.lean#L326-L387
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/TotallyPositiveTraceGeOfNormDiscr.lean#L326-L387

import Definitions.hex_f2.hex_29.Def_Formalism_SharpRestriction_GlobalSchurBounds_SlopeMaxOpenOfHookTwoLeV
import Definitions.hex_c4.hex_da.Def_Formalism_LocalRingCardinality_PosOfIsomEmb
import Definitions.hex_fa.hex_54.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_TransferenceMinima
import Definitions.hex_d6.hex_1d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_UpperSlopeOfMaximalConstant
import Definitions.hex_57.hex_f7.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PShortFrame
import Definitions.hex_f2.hex_0b.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PCoord
import Definitions.hex_c8.hex_d0.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_BranchingIntegralNormalised
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
import Definitions.hex_d3.hex_3e.Def_Formalism_SharpRestriction_GlobalSchurBounds_TotallyPositiveTraceGeOfNormDiscr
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
open Module NumberField
open scoped nonZeroDivisors
variable (E : Type*) [Field E] [NumberField E]

theorem Formalism.MainNotions.flipTwoThree.totally_positive_trace_ge_of_norm_discr (β : E) (hpos : ∀ τ : E →+* ℂ, ∃ c : ℝ, 0 < c ∧ τ β = c)
    (hN : (1 : ℚ) ≤ |Algebra.norm ℚ β| * ((discr E).natAbs : ℚ) ^ 2) :
    (finrank ℚ E : ℝ) / (|(discr E : ℝ)| ^ ((1 : ℝ) / (finrank ℚ E : ℝ))) ^ 2 ≤
      ((Algebra.trace ℚ E β : ℚ) : ℝ) := by sorry
