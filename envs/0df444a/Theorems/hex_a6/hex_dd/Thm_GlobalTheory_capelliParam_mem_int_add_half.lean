-- Prove2me | Theorems.hex_a6.hex_dd.Thm_GlobalTheory_capelliParam_mem_int_add_half
-- name    : GlobalTheory.capelliParam_mem_int_add_half
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T18:27:12.784944+00:00
-- url     : https://prove2.me/theorems/a6dda6b9-3582-5f34-aaf0-6918ef54fda7
-- title:
--   Global Theory: capelli Param mem int add half
-- statement:
--   The Global Theory construction uses the capelli Param mem int add half property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/CapelliParamMemIntAddHalf.lean#L9-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/CapelliParamMemIntAddHalf.lean#L9-L23

import Mathlib
import Definitions.hex_fe.hex_32.Def_Formalism_HermitianCurvature_StatementQ
import Definitions.hex_84.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsHarishChandraParamOfTypeOfUnitaryW
import Definitions.hex_8a.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SupExistsOfInterlaced
import Definitions.hex_20.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CapelliParamMemIntAddHalf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants
open GlobalTheory

theorem GlobalTheory.capelliParam_mem_int_add_half : ∀ (k r : ℕ) (Wp : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp] (z : Fin (2 * r + k + 1) → ℂ) (π : Q.Mx k r → (Wp →L[ℂ] Wp)) (u : ℕ → ℝ), inWb k r z → 0 < Tz k r z → Q.IsType k r z π u → ∀ i ∈ Finset.Icc 1 k, ∃ m : ℤ, u i = (m : ℝ) + ((k : ℝ) - 1) / 2 := by sorry
