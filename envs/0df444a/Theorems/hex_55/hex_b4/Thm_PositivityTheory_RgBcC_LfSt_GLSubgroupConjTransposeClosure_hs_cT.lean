-- Prove2me | Theorems.hex_55.hex_b4.Thm_PositivityTheory_RgBcC_LfSt_GLSubgroupConjTransposeClosure_hs_cT
-- name    : PositivityTheory.RgBcC.LfSt.GLSubgroupConjTransposeClosure.hs_cT
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T05:22:18.989155+00:00
-- url     : https://prove2.me/theorems/55b4366f-d478-5f8c-8f42-940e58428489
-- title:
--   GLSubgroup Conj Transpose Closure: hs c T
-- statement:
--   The GLSubgroup Conj Transpose Closure construction uses the hs c T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/GLMatrixDerivatives/UnitaryMemGLs.lean#L99-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/GLMatrixDerivatives/UnitaryMemGLs.lean#L99-L102

import Definitions.hex_2a.hex_b6.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_GLMatrixDerivatives_FrameDer
import Definitions.hex_27.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PositiveConeStructure
import Definitions.hex_78.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LengthFunctionFactsHold
import Definitions.hex_8a.hex_4a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_GLMatrixDerivatives_UnitaryMemGLs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset Filter Topology
open scoped ContDiff ComplexConjugate NNReal ComplexOrder
open PositivityTheory PositivityTheory.RgBcC PositivityTheory.RgBcC.LfSt PositivityTheory.RgBcC.LfSt.GLSubgroupConjTransposeClosure
open PositivityTheory.RgBcC PositivityTheory.RgBcC.LfSt
open PositivityTheory.RgTw (Mat G th tw hb)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
attribute [local instance] PositivityTheory.RgBcC.LfSt.GLSubgroupConjTransposeClosure._p2m_local_instance_4470342760_19
attribute [local instance] PositivityTheory.RgBcC.LfSt.GLSubgroupConjTransposeClosure._p2m_local_instance_4470342760_21
attribute [local instance] PositivityTheory.RgBcC.LfSt.GLSubgroupConjTransposeClosure._p2m_local_instance_4470342760_23
attribute [local instance] PositivityTheory.RgBcC.LfSt.GLSubgroupConjTransposeClosure._p2m_local_instance_4470342760_26

theorem PositivityTheory.RgBcC.LfSt.GLSubgroupConjTransposeClosure.hs_cT (y : Mat n) : GlobalTheory.CompanionTheory.LengthGL.hs yᴴ = GlobalTheory.CompanionTheory.LengthGL.hs y := by sorry
