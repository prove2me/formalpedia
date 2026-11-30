-- Prove2me | Theorems.hex_85.hex_21.Thm_GlobalTheory_CoeffComplete_natCast_smul_pow_eq
-- name    : GlobalTheory.CoeffComplete.natCast_smul_pow_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:57:07.552397+00:00
-- url     : https://prove2.me/theorems/8521f811-7d46-52e0-91a0-9a21b03c1e31
-- title:
--   Coeff Complete: nat Cast smul pow eq
-- statement:
--   The Coeff Complete construction uses the nat Cast smul pow eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CompleteSpaceOfFinitePadicIntUnitBall.lean#L16-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CompleteSpaceOfFinitePadicIntUnitBall.lean#L16-L17

import Mathlib
import Definitions.hex_39.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsAlgebraMapEqRoot
import Definitions.hex_d9.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompleteSpaceOfFinitePadicIntUnitBall
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.BK
open GlobalTheory GlobalTheory.CoeffComplete
open Filter Topology
variable {l : ℕ} [Fact l.Prime] {O K : Type} [CommRing O] [Algebra ℤ_[l] O]
  [NormedField K] [Algebra O K] [IsUnitBall O K] [NormedAlgebra ℚ_[l] K]

theorem GlobalTheory.CoeffComplete.natCast_smul_pow_eq (k : ℕ) (z : O) : ((l : ℤ_[l]) ^ k) • z = (l : O) ^ k * z := by sorry
