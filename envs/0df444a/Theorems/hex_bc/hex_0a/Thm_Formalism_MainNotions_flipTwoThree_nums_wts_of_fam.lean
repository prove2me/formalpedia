-- Prove2me | Theorems.hex_bc.hex_0a.Thm_Formalism_MainNotions_flipTwoThree_nums_wts_of_fam
-- name    : Formalism.MainNotions.flipTwoThree.nums_wts_of_fam
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T13:07:19.058543+00:00
-- url     : https://prove2.me/theorems/bc0a7908-491d-5705-bf63-7f24d7dfa0c6
-- title:
--   flip Two Three: nums wts of fam
-- statement:
--   The flip Two Three construction uses the nums wts of fam property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/SevenLogLeLOfPowerBound.lean#L698-L747
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/SevenLogLeLOfPowerBound.lean#L698-L747

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_29.hex_b9.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_SevenLogLeLOfPowerBound
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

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
open Formalism.BasicNotions Formalism.MainNotions

theorem Formalism.MainNotions.flipTwoThree.nums_wts_of_fam {eps : ℝ} (Fm : FamP eps)
    (hT : ∃ Cc x0 : ℝ, ∀ x ≥ x0, ∀ (i : Fm.Ix x) u,
      Real.log (((Fm.D x i).mem u).A.T : ℝ) ≤ Cc * (Fm.D x i).R.m * (Fm.L x i).sc.L)
    (hDl : ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, |(Fm.L x i).logDerivativeAtOne| ≤ (Fm.L x i).sc.x ^ (Fm.L x i).sc.eps) :
    ∃ Cn₀ : ℝ, ∀ Cn ≥ Cn₀, ∀ cL ≥ (3 : ℝ), ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x,
      (∀ u, Nums (Fm.D x i) (Tu (Fm.D x i) u) ((Fm.D x i).host.g 0) ((Fm.D x i).host.g 1) Cn (Fm.L x i).sc.x
        (Fm.L x i).sc.b (cL * (Fm.L x i).sc.L) (Fm.L x i).sc.b' (Fm.L x i).Sc (Fm.L x i).etaSz) ∧
      (∀ u, Wts (Fm.D x i) u Cn (Fm.L x i).sc.x (Fm.L x i).sc.b (Fm.L x i).sc.b' (Fm.L x i).Sc (Fm.L x i).etaSz) := by sorry
