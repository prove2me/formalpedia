-- Prove2me | Theorems.hex_50.hex_5c.Thm_Formalism_MainNotions_flipTwoThree_exists_short_basis_lattice_pow
-- name    : Formalism.MainNotions.flipTwoThree.exists_short_basis_lattice_pow
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T10:27:40.90016+00:00
-- url     : https://prove2.me/theorems/505c7538-854d-5ffe-aaa1-a99ca603687c
-- title:
--   flip Two Three: exists short basis lattice pow
-- statement:
--   The flip Two Three construction uses the exists short basis lattice pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/TotallyPositiveTraceGeOfNormDiscr.lean#L877-L918
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/TotallyPositiveTraceGeOfNormDiscr.lean#L877-L918

import Definitions.hex_f2.hex_29.Def_Formalism_SharpRestriction_GlobalSchurBounds_SlopeMaxOpenOfHookTwoLeV
import Definitions.hex_c4.hex_da.Def_Formalism_LocalRingCardinality_PosOfIsomEmb
import Definitions.hex_fa.hex_54.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_TransferenceMinima
import Definitions.hex_d6.hex_1d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_UpperSlopeOfMaximalConstant
import Definitions.hex_57.hex_f7.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PShortFrame
import Definitions.hex_f2.hex_0b.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PCoord
import Definitions.hex_c8.hex_d0.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_BranchingIntegralNormalised
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
import Definitions.hex_d3.hex_3e.Def_Formalism_SharpRestriction_GlobalSchurBounds_TotallyPositiveTraceGeOfNormDiscr
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank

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

theorem Formalism.MainNotions.flipTwoThree.exists_short_basis_lattice_pow {E : Type} [Field E] [NumberField E] [StarRing E] (hT : PI.TransferenceMinima) (S : HSpace E)
    (hpos : ∀ (τ : E →+* ℂ) (x : S.V), x ≠ 0 → ∃ c : ℝ, 0 < c ∧ τ (S.hT x x) = (c : ℂ))
    (L : Submodule (𝓞 E) S.V) (hL : Submodule.IsLattice E L) (q T f : ℕ) (hf : finrank ℚ E = 2 * f)
    (hq0 : q ≠ 0) (hqT : q ≤ T ^ (2 * f)) (hLat : LatT S q L) (hrk : 0 < S.rank) :
    ∃ y : Fin S.rank → S.V, (∀ a, y a ∈ L) ∧ LinearIndependent E y ∧
      ∀ a, ((Algebra.trace ℚ E (S.hT (y a) (y a)) : ℚ) : ℝ) / (2 * f) ≤
        (S.rank : ℝ) ^ 2 * T * (|(discr E : ℝ)| ^ ((1 : ℝ) / (finrank ℚ E : ℝ))) ^ 2 := by sorry
