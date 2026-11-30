-- Prove2me | Theorems.hex_52.hex_27.Thm_Formalism_MainNotions_flipTwoThree_numsL_of_fam
-- name    : Formalism.MainNotions.flipTwoThree.numsL_of_fam
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T21:06:37.887204+00:00
-- url     : https://prove2.me/theorems/5227ce79-14b1-5dd6-8aa7-766ffe28bc01
-- title:
--   flip Two Three: nums L of fam
-- statement:
--   The flip Two Three construction uses the nums L of fam property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/SlopesMFOfCountFam.lean#L17-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/SlopesMFOfCountFam.lean#L17-L23

import Definitions.hex_29.hex_b9.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_SevenLogLeLOfPowerBound
import Definitions.hex_de.hex_f6.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsL
import Definitions.hex_a6.hex_1f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_SlopesMFOfCountFam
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory

theorem Formalism.MainNotions.flipTwoThree.numsL_of_fam {eps : ℝ} (Fm : FamP eps) (hC : Lnk.CountF Fm)
    (hDl : ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, |(Fm.L x i).logDerivativeAtOne| ≤ (Fm.L x i).sc.x ^ (Fm.L x i).sc.eps) :
    ∃ Cn cL x0 : ℝ, 0 ≤ cL ∧ ∀ x ≥ x0, ∀ i : Fm.Ix x,
      JSL.NumsL (Fm.D x i) (Fm.L x i) Cn cL ∧ JSL.WtsL (Fm.D x i) (Fm.L x i) Cn := by sorry
