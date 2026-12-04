-- Prove2me | Theorems.hex_6b.hex_cb.Thm_Formalism_MainNotions_flipTwoThree_rational_transference_short_basis
-- name    : Formalism.MainNotions.flipTwoThree.rational_transference_short_basis
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T10:26:07.322767+00:00
-- url     : https://prove2.me/theorems/6bcb90a1-9a6d-5297-b64e-f4643435558c
-- title:
--   flip Two Three: rational transference short basis
-- statement:
--   The flip Two Three construction uses the rational transference short basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/TotallyPositiveTraceGeOfNormDiscr.lean#L47-L272
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/TotallyPositiveTraceGeOfNormDiscr.lean#L47-L272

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
open Module
open scoped InnerProductSpace Matrix
variable {V : Type*} [AddCommGroup V] [Module ℚ V] {d : ℕ}

theorem Formalism.MainNotions.flipTwoThree.rational_transference_short_basis (hT : PI.TransferenceMinima) (hd : 0 < d)
    (B : V →ₗ[ℚ] V →ₗ[ℚ] ℚ) (hsymm : ∀ x y, B x y = B y x) (hpos : ∀ x, x ≠ 0 → 0 < B x x)
    (b : Basis (Fin d) ℚ V) (κ : ℝ) (hκ : 0 < κ)
    (hdual : ∀ x : V, x ≠ 0 → (∀ i, ∃ z : ℤ, B x (b i) = z) → κ ^ 2 ≤ ((B x x : ℚ) : ℝ)) :
    ∃ y : Fin d → V, (∀ j, y j ∈ Submodule.span ℤ (Set.range b)) ∧ LinearIndependent ℚ y ∧
      ∀ j, ((B (y j) (y j) : ℚ) : ℝ) ≤ (d : ℝ) ^ 2 / κ ^ 2 := by sorry
