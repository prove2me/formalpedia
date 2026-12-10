-- Prove2me | Theorems.hex_7b.hex_18.Thm_GlobalTheory_Core_Diag_exp_neg_le_two_fifths
-- name    : GlobalTheory.Core.Diag.exp_neg_le_two_fifths
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T14:59:47.748106+00:00
-- url     : https://prove2.me/theorems/7b1851eb-07ac-506b-917e-d95763205d2e
-- title:
--   Diag: exp neg le two fifths
-- statement:
--   The Diag construction uses the exp neg le two fifths property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/DiagonalTheoremOfFourPointBounds.lean#L24-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/DiagonalTheoremOfFourPointBounds.lean#L24-L34

import Mathlib
import Definitions.hex_05.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_GammaRangeOfSizeHypotheses
import Definitions.hex_80.hex_9d.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_DiagSmall
import Definitions.hex_26.hex_94.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_FinrankLeRankOnAdd
import Definitions.hex_57.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsScaleWithBoundedGamma
import Definitions.hex_b8.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ToGlob0
import Definitions.hex_73.hex_49.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ExpQuarterMulExpQuarterLeTwo
import Definitions.hex_09.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_CorankOneIsEquivalenceOnRow
import Definitions.hex_82.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RowsPtAt
import Definitions.hex_bd.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_CollSBound
import Definitions.hex_14.hex_e8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DiagCLC
import Definitions.hex_70.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_FinXClosed
import Definitions.hex_2c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AbstractDiagonalBoundCollisionsCountedOnceStatement
import Definitions.hex_f7.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_GramPoincareHilbertSchmidtDeviationLeSplitStatement
import Definitions.hex_17.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_EqualIdentificationPairPriceLeSixFifthsStatement
import Definitions.hex_34.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_KernelExpansionAbsoluteConvergenceEqualWordsStatement
import Definitions.hex_97.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DiagonalTheoremOfFourPointBounds
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_a8.hex_df.Thm_Formalism_L2_SG_Pf_BunEx_Unip_exp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.PackageTie2 GlobalTheory.Core.Diag GlobalTheory.Core.Deg
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Diag
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.Core.Diag.exp_neg_le_two_fifths {x : ℝ} (hx : 2 ≤ x) : Real.exp (-x) ≤ 2 / 5 * Real.exp (-x / 2) := by sorry
