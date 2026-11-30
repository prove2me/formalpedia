-- Prove2me | Theorems.hex_7e.hex_3c.Thm_Formalism_MainNotions_GlobalTheoryTheory_slopesMF_of_count
-- name    : Formalism.MainNotions.GlobalTheoryTheory.slopesMF_of_count
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:05:45.762247+00:00
-- url     : https://prove2.me/theorems/7e3c8333-e3ca-58e6-a7a3-fbb7fa0703f2
-- title:
--   Global Theory Theory: slopes MF of count
-- statement:
--   The Global Theory Theory construction uses the slopes MF of count property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/JointsL.lean#L1735-L1742
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/JointsL.lean#L1735-L1742

import Definitions.hex_e2.hex_92.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsF
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Definitions.hex_9c.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_Chosen
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_de.hex_f6.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory
open Formalism.BasicNotions Formalism.MainNotions
open Formalism.MainNotions.GlobalTheoryTheory.JSL
open Formalism.FrobeniusOrbits

theorem Formalism.MainNotions.GlobalTheoryTheory.slopesMF_of_count {eps : ℝ} (Fm : FamP eps) (Cn cL : ℝ) (hcL : 0 ≤ cL)
    (h5 : flipTwoThree.ConclusionF5 Fm) (h6 : flipTwoThree.ConclusionF6 Fm)
    (hE : ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x,
      NumsL (Fm.D x i) (Fm.L x i) Cn cL ∧ WtsL (Fm.D x i) (Fm.L x i) Cn ∧
        ∀ u, Nonempty (flipTwoThree.ColVal (Fm.D x i) u))
    (hC : Lnk.CountF Fm) : Lnk.SlopesMF Fm := by sorry
