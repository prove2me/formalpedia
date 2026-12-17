-- Prove2me | Theorems.hex_6e.hex_1e.Thm_GlobalTheory_CurvInterp_Block_conn_submatrix
-- name    : GlobalTheory.CurvInterp.Block.conn_submatrix
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T08:16:55.897627+00:00
-- url     : https://prove2.me/theorems/6e1efe73-3ba1-5ff1-b706-c7d95849e68b
-- title:
--   Block: conn submatrix
-- statement:
--   The Block construction uses the conn submatrix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlockModelPosFrameBound.lean#L104-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlockModelPosFrameBound.lean#L104-L114

import Mathlib
import Definitions.hex_78.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelGramPosSemidef
import Definitions.hex_3e.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoincareMetricBoundPuncturedPolydiscStatement
import Definitions.hex_80.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeChartBoundsOfSchurLemW
import Definitions.hex_8c.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeMetricGramMatrixLocalHolomorphicImPart
import Definitions.hex_1b.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnectionMatrixGramOperatorNormLe
import Definitions.hex_e0.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulInvMulPosSemidefUniformBound
import Definitions.hex_c5.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SchurComplementBlockQuadraticLowerBound
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_bb.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockModelPosFrameBound
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open Matrix Filter Topology GlobalTheory.HermFrame
open scoped ComplexOrder ContDiff
noncomputable section
open GlobalTheory GlobalTheory.CurvInterp GlobalTheory.CurvInterp.Block
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

theorem GlobalTheory.CurvInterp.Block.conn_submatrix {M : E → Matrix n n ℂ} {z : E} (hM : (M z).PosDef) {j : m → n} (hj : Function.Injective j)
    (h0 : ∀ s b, s ∉ Set.range j → M z s (j b) = 0) (ξ : E) :
    conn (fun x => (M x).submatrix j j) z ξ = (conn M z ξ).submatrix j j := by sorry
