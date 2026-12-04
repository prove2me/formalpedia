-- Prove2me | Theorems.hex_b7.hex_e6.Thm_Formalism_MainNotions_flipTwoThree_one_le_norm_mul_absNorm_discr
-- name    : Formalism.MainNotions.flipTwoThree.one_le_norm_mul_absNorm_discr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T10:26:11.295731+00:00
-- url     : https://prove2.me/theorems/b7e6b06e-99be-57b0-8160-9f62ea1ab859
-- title:
--   flip Two Three: one le norm mul abs Norm discr
-- statement:
--   The flip Two Three construction uses the one le norm mul abs Norm discr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/TotallyPositiveTraceGeOfNormDiscr.lean#L672-L713
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/TotallyPositiveTraceGeOfNormDiscr.lean#L672-L713

import Definitions.hex_f2.hex_29.Def_Formalism_SharpRestriction_GlobalSchurBounds_SlopeMaxOpenOfHookTwoLeV
import Definitions.hex_c4.hex_da.Def_Formalism_LocalRingCardinality_PosOfIsomEmb
import Definitions.hex_fa.hex_54.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_TransferenceMinima
import Definitions.hex_d6.hex_1d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_UpperSlopeOfMaximalConstant
import Definitions.hex_57.hex_f7.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PShortFrame
import Definitions.hex_f2.hex_0b.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PCoord
import Definitions.hex_c8.hex_d0.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_BranchingIntegralNormalised
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
import Definitions.hex_d3.hex_3e.Def_Formalism_SharpRestriction_GlobalSchurBounds_TotallyPositiveTraceGeOfNormDiscr
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
open Module NumberField Formalism.BasicNotions
open scoped nonZeroDivisors
variable {E : Type} [Field E] [NumberField E]

theorem Formalism.MainNotions.flipTwoThree.one_le_norm_mul_absNorm_discr (β : E) (hβ : β ≠ 0) (J : Ideal (𝓞 E)) (hJ : J ≠ ⊥)
    (h : ∀ a ∈ J, algebraMap (𝓞 E) E a * β ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 E)⁰ E)) :
    (1 : ℚ) ≤ |Algebra.norm ℚ β| * (Ideal.absNorm J : ℚ) * ((discr E).natAbs : ℚ) := by sorry
