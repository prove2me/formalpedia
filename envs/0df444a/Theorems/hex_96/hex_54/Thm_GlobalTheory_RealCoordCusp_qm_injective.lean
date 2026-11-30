-- Prove2me | Theorems.hex_96.hex_54.Thm_GlobalTheory_RealCoordCusp_qm_injective
-- name    : GlobalTheory.RealCoordCusp.qm_injective
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:55:31.589851+00:00
-- url     : https://prove2.me/theorems/9654551b-d706-5861-b7c6-c303a2a52804
-- title:
--   Real Coord Cusp: qm injective
-- statement:
--   The Real Coord Cusp construction uses the qm injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/CuspIntegralBasisCovolumeConstant.lean#L140-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/CuspIntegralBasisCovolumeConstant.lean#L140-L149

import Mathlib
import Definitions.hex_e9.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsRealCoord
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_da.hex_83.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_TauReduction_BlockGramReduction_BlockDiagonalMulVecApply
import Definitions.hex_59.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CuspIntegralBasisCovolumeConstant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix Formalism.MainNotions.S GlobalTheory.CuspGeo GlobalTheory.ClassFin
open scoped Topology
open GlobalTheory GlobalTheory.RealCoordCusp
variable (I : AutInst)

theorem GlobalTheory.RealCoordCusp.qm_injective : Function.Injective (qm I) := by sorry
