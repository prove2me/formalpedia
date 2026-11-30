-- Prove2me | Theorems.hex_86.hex_f6.Thm_Formalism_FourierDecayAlt_P_PBB_block_schur
-- name    : Formalism.FourierDecayAlt.P.PBB.block_schur
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:41:03.105025+00:00
-- url     : https://prove2.me/theorems/86f6c700-d40c-56ad-83a7-97e4c9864cc2
-- title:
--   PBB: block schur
-- statement:
--   The PBB construction uses the block schur property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/AdmissibleWordMemBoundedLetterLists.lean#L35-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/AdmissibleWordMemBoundedLetterLists.lean#L35-L75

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

theorem Formalism.FourierDecayAlt.P.PBB.block_schur {X ι : Type} [Fintype ι] (Y : Finset X) (κ : X → X → ℂ) (hκ : TB.PSDOn Y κ)
    (a w b : ι → X → X → ℂ) (hB : ∀ v, KB.BlockPSD Y Y (a v) (w v) (b v)) :
    ‖∑ p ∈ Y, ∑ q ∈ Y, κ p q * ∏ v, w v p q‖ ≤
      ((∑ p ∈ Y, ∑ q ∈ Y, κ p q * ∏ v, a v p q).re + (∑ p ∈ Y, ∑ q ∈ Y, κ p q * ∏ v, b v p q).re) / 2 := by sorry
