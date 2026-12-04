-- Prove2me | Theorems.hex_c1.hex_12.Thm_P2M_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_CmpZeroPf_sum_mulVec__b1a3a7a01f27
-- name    : P2M_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_CmpZeroPf_sum_mulVec__b1a3a7a01f27
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:57:15.668089+00:00
-- url     : https://prove2.me/theorems/c112f53c-68e8-5e46-967f-5e8d9e21a912
-- title:
--   P2 M Formalism Fourier Decay Alt P Cut MP Smooth Transfer Regularity Cmp Zero Pf sum mul Vec  b1a3a7a01f27: P2 M Formalism Fourier Decay Alt P Cut MP Smooth Transfer Regularity Cmp Zero Pf sum mul Vec
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Cut MP Smooth Transfer Regularity Cmp Zero Pf sum mul Vec  b1a3a7a01f27 construction uses the P2 M Formalism Fourier Decay Alt P Cut MP Smooth Transfer Regularity Cmp Zero Pf sum mul Vec  b1a3a7a01f27 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CompactZeroHolds.lean#L187-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CompactZeroHolds.lean#L187-L191

import Definitions.hex_38.hex_2c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChartEqsOfParts
import Definitions.hex_ce.hex_db.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermSumRight
import Definitions.hex_8f.hex_c1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StabilizerFixesTailCoords
import Definitions.hex_89.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactZeroHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexOrder
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.CmpZeroPf
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}

theorem P2M_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_CmpZeroPf_sum_mulVec__b1a3a7a01f27 {ι : Type*} (s : Finset ι) (M : ι → B.Mat k r) (v : Fin (2 * r + k + 1) → ℂ) :
    (∑ i ∈ s, M i) *ᵥ v = ∑ i ∈ s, M i *ᵥ v := by sorry

alias «Formalism».«FourierDecayAlt».«P».«CutMP».«SmoothTransferRegularity».«CmpZeroPf».«sum_mulVec'» := P2M_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_CmpZeroPf_sum_mulVec__b1a3a7a01f27
