-- Prove2me | Theorems.hex_a6.hex_05.Thm_GlobalTheory_CoeffComplete_norm_natCast_prime_eq
-- name    : GlobalTheory.CoeffComplete.norm_natCast_prime_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:57:13.335264+00:00
-- url     : https://prove2.me/theorems/a605b37a-8494-5642-80bb-676c7cfab468
-- title:
--   Coeff Complete: norm nat Cast prime eq
-- statement:
--   The Coeff Complete construction uses the norm nat Cast prime eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CompleteSpaceOfFinitePadicIntUnitBall.lean#L12-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CompleteSpaceOfFinitePadicIntUnitBall.lean#L12-L14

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

theorem GlobalTheory.CoeffComplete.norm_natCast_prime_eq : ‖(l : K)‖ = (l : ℝ)⁻¹ := by sorry
