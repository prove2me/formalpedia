-- Prove2me | Theorems.hex_c2.hex_41.Thm_GlobalTheory_NormSum_Minor_mulR_coordV
-- name    : GlobalTheory.NormSum.Minor.mulR_coordV
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T16:24:59.266097+00:00
-- url     : https://prove2.me/theorems/c24114d9-5252-5d5c-beef-c8c7f4d9ab05
-- title:
--   Minor: mul R coord V
-- statement:
--   The Minor construction uses the mul R coord V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ApplyAtOriginMinorProductLinear.lean#L143-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ApplyAtOriginMinorProductLinear.lean#L143-L148

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_3c.hex_71.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CardToMultisetEqDegree
import Definitions.hex_7d.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_DifferentiablePolyDeriv
import Definitions.hex_7c.hex_61.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_MulConjTransposeEqOneOfOrthonormal
import Definitions.hex_62.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ApplyAtOriginMinorProductLinear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
open GlobalTheory GlobalTheory.NormSum GlobalTheory.NormSum.Minor
open ReciprocityTheory.ChartRestriction.G Matrix
variable {D : D7} {a d : ℕ}

theorem GlobalTheory.NormSum.Minor.mulR_coordV (u : D.what₂.Tau → Matrix (Fin a) (Fin a) ℂ) (l : GL3Theta.Idx D a d) :
    mulR u (coordV D l) = ∑ k, u l.1 l.2.2 k • coordV D (l.1, l.2.1, k) := by sorry
