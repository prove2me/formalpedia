-- Prove2me | Theorems.hex_a7.hex_61.Thm_Formalism_MainNotions_flipTwoThree_slopesMF_of_count_fam
-- name    : Formalism.MainNotions.flipTwoThree.slopesMF_of_count_fam
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T12:45:42.326535+00:00
-- url     : https://prove2.me/theorems/a7616ae9-450d-523d-870e-c76df0aba013
-- title:
--   flip Two Three: slopes MF of count fam
-- statement:
--   The flip Two Three construction uses the slopes MF of count fam property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/SlopesMFOfCountFam.lean#L25-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/SlopesMFOfCountFam.lean#L25-L32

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

theorem Formalism.MainNotions.flipTwoThree.slopesMF_of_count_fam {eps : ℝ} (Fm : FamP eps) (h5 : ConclusionF5 Fm) (h6 : ConclusionF6 Fm) (hC : Lnk.CountF Fm)
    (hDl : ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, |(Fm.L x i).logDerivativeAtOne| ≤ (Fm.L x i).sc.x ^ (Fm.L x i).sc.eps)
    (hCV : ∃ x0 : ℝ, ∀ x ≥ x0, ∀ (i : Fm.Ix x) u, Nonempty (ColVal (Fm.D x i) u)) : Lnk.SlopesMF Fm := by sorry
