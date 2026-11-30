-- Prove2me | Theorems.hex_c3.hex_eb.Thm_GlobalTheory_BK_AhatEq_toAhat_derivative
-- name    : GlobalTheory.BK.AhatEq.toAhat_derivative
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T17:36:00.489327+00:00
-- url     : https://prove2.me/theorems/c3ebcd32-3819-4268-825b-85ee26516230
-- title:
--   Ahat Eq: to Ahat derivative
-- statement:
--   The Ahat Eq construction uses the to Ahat derivative property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ConstantCoeffTaylor.lean#L266-L280
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ConstantCoeffTaylor.lean#L266-L280

import Mathlib
import Definitions.hex_b5.hex_23.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_SndDualLiftAlgebraMap
import Definitions.hex_15.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConstantCoeffTaylor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.BK PowerSeries Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.BK GlobalTheory.BK.AhatEq
variable (O K : Type) [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K]
  [IsUnitBall O K] (l e : ℕ) [Fact l.Prime] [NormedAlgebra ℚ_[l] K]
variable [NeZero e]
variable [CompleteSpace K]

theorem GlobalTheory.BK.AhatEq.toAhat_derivative (x : (AdjoinRoot (Polynomial.X ^ e + Polynomial.C (l : K)))⟦X⟧) :
    toAhat O K l e (PowerSeries.derivative _ x) = dHat O K l e (toAhat O K l e x) := by sorry
