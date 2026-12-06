-- Prove2me | Theorems.hex_60.hex_45.Thm_GlobalTheory_Core_Deg_corankTwoCountBounds_of_rowCountBoundsUniform
-- name    : GlobalTheory.Core.Deg.corankTwoCountBounds_of_rowCountBoundsUniform
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T18:54:28.291653+00:00
-- url     : https://prove2.me/theorems/6045297e-196f-597f-889f-d914031b6fc9
-- title:
--   Deg: corank Two Count Bounds of row Count Bounds Uniform
-- statement:
--   The Deg construction uses the corank Two Count Bounds of row Count Bounds Uniform property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/CorankTwoCountBoundsOfRowCountBoundsUniform.lean#L12-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/CorankTwoCountBoundsOfRowCountBoundsUniform.lean#L12-L16

import Mathlib
import Definitions.hex_82.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RowsPtAt
import Definitions.hex_bd.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_CollSBound
import Definitions.hex_94.hex_a7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LoopEvaluationThresholdZero
import Definitions.hex_bc.hex_e8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_DegenerateConstant
import Definitions.hex_d7.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_LoopTerm
import Definitions.hex_31.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CorankTwoCountBoundsOfRowCountBoundsUniform
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.PackageTie2 Formalism.L2.SG.TermTieOf GlobalTheory.Core.Deg
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Deg

theorem GlobalTheory.Core.Deg.corankTwoCountBounds_of_rowCountBoundsUniform : ∀ S : Set ℝ, CntOn S → CountBoundOn S := by sorry
