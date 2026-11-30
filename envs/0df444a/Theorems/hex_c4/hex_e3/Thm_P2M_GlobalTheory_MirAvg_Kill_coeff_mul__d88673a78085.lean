-- Prove2me | Theorems.hex_c4.hex_e3.Thm_P2M_GlobalTheory_MirAvg_Kill_coeff_mul__d88673a78085
-- name    : P2M_GlobalTheory_MirAvg_Kill_coeff_mul__d88673a78085
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T15:10:11.299055+00:00
-- url     : https://prove2.me/theorems/c4e33f0a-19a4-559b-9638-bcfb4294e20e
-- title:
--   P2 M Global Theory Mir Avg Kill coeff mul  d88673a78085: P2 M Global Theory Mir Avg Kill coeff mul  d88673a78085
-- statement:
--   The P2 M Global Theory Mir Avg Kill coeff mul  d88673a78085 construction uses the P2 M Global Theory Mir Avg Kill coeff mul  d88673a78085 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CentralIdempotentMulMirabolicDetAverageEqZero.lean#L37-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CentralIdempotentMulMirabolicDetAverageEqZero.lean#L37-L40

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

theorem P2M_GlobalTheory_MirAvg_Kill_coeff_mul__d88673a78085 (a b : MonoidAlgebra ℂ G) (x : G) :
    (a * b).coeff x = ∑ q, a.coeff q * b.coeff (q⁻¹ * x) := by sorry

alias «GlobalTheory».«MirAvg».«Kill».«coeff_mul'» := P2M_GlobalTheory_MirAvg_Kill_coeff_mul__d88673a78085
