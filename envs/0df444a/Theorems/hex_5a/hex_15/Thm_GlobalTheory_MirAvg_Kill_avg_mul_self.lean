-- Prove2me | Theorems.hex_5a.hex_15.Thm_GlobalTheory_MirAvg_Kill_avg_mul_self
-- name    : GlobalTheory.MirAvg.Kill.avg_mul_self
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:51:37.107218+00:00
-- url     : https://prove2.me/theorems/5a15cf40-3f0d-5247-9bbb-a41203b13ec0
-- title:
--   Kill: avg mul self
-- statement:
--   The Kill construction uses the avg mul self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CentralIdempotentMulMirabolicDetAverageEqZero.lean#L49-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CentralIdempotentMulMirabolicDetAverageEqZero.lean#L49-L64

import Mathlib
import Definitions.hex_b5.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SeriesKillsAvg
import Definitions.hex_e6.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CentralIdempotentOfIrrCharacterOrthogonalCentral
import Definitions.hex_a3.hex_50.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CentralIdempotentMulMirabolicDetAverageEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.GLq GlobalTheory.MirAvg Polynomial
noncomputable section
open GlobalTheory GlobalTheory.MirAvg GlobalTheory.MirAvg.Kill
variable {G : Type} [Group G] [Fintype G]

theorem GlobalTheory.MirAvg.Kill.avg_mul_self (P : G → Prop) [DecidablePred P] (χ : G →* ℂ)
    (hm : ∀ x y, P x → P y → P (x * y)) (hi : ∀ x, P x → P x⁻¹) :
    avg P χ * avg P χ = ((Finset.univ.filter P).card : ℂ) • avg P χ := by sorry
