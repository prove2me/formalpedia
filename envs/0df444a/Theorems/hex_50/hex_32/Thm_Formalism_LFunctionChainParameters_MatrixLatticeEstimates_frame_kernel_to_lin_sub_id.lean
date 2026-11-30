-- Prove2me | Theorems.hex_50.hex_32.Thm_Formalism_LFunctionChainParameters_MatrixLatticeEstimates_frame_kernel_to_lin_sub_id
-- name    : Formalism.LFunctionChainParameters.MatrixLatticeEstimates.frame_kernel_to_lin_sub_id
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T09:03:25.30852+00:00
-- url     : https://prove2.me/theorems/503205d5-4a10-4f1d-923c-8672ffe56254
-- title:
--   Matrix Lattice Estimates: frame kernel to lin sub id
-- statement:
--   The Matrix Lattice Estimates construction uses the frame kernel to lin sub id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SizeWindowBrackets/ChainSlopeWindows/JointDModelAppliesUnitLattice.lean#L40-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SizeWindowBrackets/ChainSlopeWindows/JointDModelAppliesUnitLattice.lean#L40-L44

import Definitions.hex_9d.hex_55.Def_Formalism_SizeWindowBrackets_FrameTraceRatioFinEquiv
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_de.hex_85.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_TraceConjTransposeMulSelf
import Definitions.hex_4d.hex_e6.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_CorollaryModelSideCondition
import Definitions.hex_db.hex_35.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_ExistsNsmulMem
import Definitions.hex_7d.hex_4e.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_JointDModelAppliesUnitLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField Matrix
open Formalism.CorankShareLayerCake.FR Formalism.HN
noncomputable section
open Formalism Formalism.LFunctionChainParameters Formalism.LFunctionChainParameters.MatrixLatticeEstimates
open Formalism.LFunctionChainParameters.HilbertSchmidtNormSquare (hsSq)
variable {m n o : Type} [Fintype m] [Fintype n] [Fintype o] [DecidableEq m] [DecidableEq n]
  [DecidableEq o]

theorem Formalism.LFunctionChainParameters.MatrixLatticeEstimates.frame_kernel_to_lin_sub_id (c : ℝ) (A : Matrix m n ℂ) :
    frK c (Matrix.toEuclideanLin A) - LinearMap.id
      = Matrix.toEuclideanLin ((c : ℂ) • (Aᴴ * A) - 1) := by sorry
