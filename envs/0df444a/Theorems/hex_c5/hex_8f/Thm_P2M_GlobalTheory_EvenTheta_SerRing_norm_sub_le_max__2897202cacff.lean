-- Prove2me | Theorems.hex_c5.hex_8f.Thm_P2M_GlobalTheory_EvenTheta_SerRing_norm_sub_le_max__2897202cacff
-- name    : P2M_GlobalTheory_EvenTheta_SerRing_norm_sub_le_max__2897202cacff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T09:20:02.770168+00:00
-- url     : https://prove2.me/theorems/c58f2743-9bb4-4e48-b72d-62657b715b4a
-- title:
--   P2 M Global Theory Even Theta Ser Ring norm sub le max  2897202cacff: P2 M Global Theory Even Theta Ser Ring norm sub le max  2897202cacff
-- statement:
--   The P2 M Global Theory Even Theta Ser Ring norm sub le max  2897202cacff construction uses the P2 M Global Theory Even Theta Ser Ring norm sub le max  2897202cacff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PadicComplexIntegralBoundedSeriesLaws.lean#L15-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PadicComplexIntegralBoundedSeriesLaws.lean#L15-L17

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_4e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaFunctionExistenceUniqueness
import Definitions.hex_0a.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableSqTh
import Definitions.hex_f9.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicComplexIntegralBoundedSeriesLaws
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.EvenTheta
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.EvenTheta GlobalTheory.EvenTheta.SerRing
variable {K : Type*} [NormedField K] [IsUltrametricDist K]

theorem P2M_GlobalTheory_EvenTheta_SerRing_norm_sub_le_max__2897202cacff (x y : K) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by sorry

alias «GlobalTheory».«EvenTheta».«SerRing».«norm_sub_le_max'» := P2M_GlobalTheory_EvenTheta_SerRing_norm_sub_le_max__2897202cacff
