-- Prove2me | Theorems.hex_59.hex_08.Thm_GlobalTheory_MirAvg_Kill_coeff_one_zOf_mul
-- name    : GlobalTheory.MirAvg.Kill.coeff_one_zOf_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:51:40.126754+00:00
-- url     : https://prove2.me/theorems/59085b3f-202a-5cf7-a6ac-0aa71a2e4fbc
-- title:
--   Kill: coeff one z Of mul
-- statement:
--   The Kill construction uses the coeff one z Of mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CentralIdempotentMulMirabolicDetAverageEqZero.lean#L66-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CentralIdempotentMulMirabolicDetAverageEqZero.lean#L66-L72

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

theorem GlobalTheory.MirAvg.Kill.coeff_one_zOf_mul (ψ : G → ℂ) (a : MonoidAlgebra ℂ G) :
    (zOf ψ * a).coeff 1 = ψ 1 / (Fintype.card G : ℂ) * tr a ψ := by sorry
