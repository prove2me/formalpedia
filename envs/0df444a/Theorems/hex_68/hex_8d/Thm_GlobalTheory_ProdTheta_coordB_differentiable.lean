-- Prove2me | Theorems.hex_68.hex_8d.Thm_GlobalTheory_ProdTheta_coordB_differentiable
-- name    : GlobalTheory.ProdTheta.coordB_differentiable
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:23:56.591597+00:00
-- url     : https://prove2.me/theorems/688d012d-0bee-5448-b8e1-eba2194b7a76
-- title:
--   Prod Theta: coord B differentiable
-- statement:
--   The Prod Theta construction uses the coord B differentiable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OrthoProductThetaMemThetaSpaceOfLattice.lean#L14-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OrthoProductThetaMemThetaSpaceOfLattice.lean#L14-L17

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_3f.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OrthoProductThetaMemThetaSpaceOfLattice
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
open GlobalTheory GlobalTheory.ProdTheta

theorem GlobalTheory.ProdTheta.coordB_differentiable (D : D7) (T : Tor D) {N N' r : ℕ} (b : Fin r → Matrix (Fin N') (Fin N) D.host.E)
    (k : Fin r) : Differentiable ℂ (coordB D T b k) := by sorry
