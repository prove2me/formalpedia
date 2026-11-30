-- Prove2me | Theorems.hex_5a.hex_eb.Thm_GlobalTheory_NormSum_MovedTheta_mul_mem_IhE
-- name    : GlobalTheory.NormSum.MovedTheta.mul_mem_IhE
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T14:03:47.86375+00:00
-- url     : https://prove2.me/theorems/5aeb3f04-3077-588c-8add-e59b3b6b4213
-- title:
--   Moved Theta: mul mem Ih E
-- statement:
--   The Moved Theta construction uses the mul mem Ih E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsRationalPointOfMemMovedThetaLattice.lean#L91-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsRationalPointOfMemMovedThetaLattice.lean#L91-L99

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_cb.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLatticeOfAdelicPoint
import Definitions.hex_09.hex_be.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsRationalPointOfMemMovedThetaLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators Pointwise
open GlobalTheory GlobalTheory.NormSum GlobalTheory.NormSum.MovedTheta
open Matrix GlobalTheory.NormSum.AdLattice
variable {D : D7} {N N' : ℕ}

theorem GlobalTheory.NormSum.MovedTheta.mul_mem_IhE {cc : Ideal (𝓞 D.host.K)} {s y : AE D} (hs : s ∈ OhE D) (hy : y ∈ IhE D cc) :
    s * y ∈ IhE D cc := by sorry
