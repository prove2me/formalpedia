-- Prove2me | Theorems.hex_79.hex_1c.Thm_P2M_GlobalTheory_RatEqui_Col_Hf_mulV__d81492a62382
-- name    : P2M_GlobalTheory_RatEqui_Col_Hf_mulV__d81492a62382
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:13:38.30113+00:00
-- url     : https://prove2.me/theorems/791ca4ef-71cd-569e-a94f-01226101f03c
-- title:
--   P2 M Global Theory Rat Equi Col Hf mul V  d81492a62382: P2 M Global Theory Rat Equi Col Hf mul V  d81492a62382
-- statement:
--   The P2 M Global Theory Rat Equi Col Hf mul V  d81492a62382 construction uses the P2 M Global Theory Rat Equi Col Hf mul V  d81492a62382 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ThetaPullbackSecondGroupRationalPointEqDetSmul.lean#L132-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ThetaPullbackSecondGroupRationalPointEqDetSmul.lean#L132-L134

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_19.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MulVSubRight
import Definitions.hex_13.hex_60.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RationalPointsIntegralPointsMembership
import Definitions.hex_cb.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLatticeOfAdelicPoint
import Definitions.hex_be.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDvdMulInvolutionAddOne
import Definitions.hex_3c.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DetRationalMatrixTwoSidedMulEqProdEmbeddingsStatement
import Definitions.hex_8b.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RationalMatrixMulThetaLatticesStatement
import Definitions.hex_ce.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryThetaConstantEqInverseDeterminantPhaseStatement
import Definitions.hex_d7.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaPullbackSecondGroupRationalPointEqDetSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.RatEqui
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.RatEqui GlobalTheory.RatEqui.Col
variable (D : D7) {N N' : ℕ}

theorem P2M_GlobalTheory_RatEqui_Col_Hf_mulV__d81492a62382 (T : Tor D) (M' : Matrix (Fin N') (Fin N') D.host.E) (M : Matrix (Fin N) (Fin N) D.host.E)
    (z w : VC D N N') : Hf D T z (mulV D M' M w) = Hf D T (mulV D (adj D M') (adj D M) z) w := by sorry

alias «GlobalTheory».«RatEqui».«Col».«Hf_mulV'» := P2M_GlobalTheory_RatEqui_Col_Hf_mulV__d81492a62382
