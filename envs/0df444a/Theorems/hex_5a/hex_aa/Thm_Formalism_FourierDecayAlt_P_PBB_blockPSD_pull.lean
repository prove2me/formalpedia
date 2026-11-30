-- Prove2me | Theorems.hex_5a.hex_aa.Thm_Formalism_FourierDecayAlt_P_PBB_blockPSD_pull
-- name    : Formalism.FourierDecayAlt.P.PBB.blockPSD_pull
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:41:04.046951+00:00
-- url     : https://prove2.me/theorems/5aaaa988-7398-58f7-83ba-3cd227a0dc7d
-- title:
--   PBB: block PSD pull
-- statement:
--   The PBB construction uses the block PSD pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/AdmissibleWordMemBoundedLetterLists.lean#L18-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/AdmissibleWordMemBoundedLetterLists.lean#L18-L33

import Definitions.hex_c5.hex_7e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBBStmt
import Definitions.hex_4f.hex_94.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TheoremPIntegralOfPlaces
import Definitions.hex_08.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_JointInstanceTheoremA
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_83.hex_1b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PeriodLatticeFactsSplitOfGeneral
import Definitions.hex_08.hex_0e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PoissonJointFirstReduction
import Definitions.hex_39.hex_88.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleWordMemBoundedLetterLists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBB
open Finset Filter Topology NumberField MeasureTheory
open scoped ComplexConjugate
noncomputable section
open Classical

theorem Formalism.FourierDecayAlt.P.PBB.blockPSD_pull {α X : Type} [DecidableEq α] (Y : Finset X) (f : X → α) (a w b : α → α → ℂ)
    (h : KB.BlockPSD (Y.image f) (Y.image f) a w b) :
    KB.BlockPSD Y Y (fun p q => a (f p) (f q)) (fun p q => w (f p) (f q)) (fun p q => b (f p) (f q)) := by sorry
