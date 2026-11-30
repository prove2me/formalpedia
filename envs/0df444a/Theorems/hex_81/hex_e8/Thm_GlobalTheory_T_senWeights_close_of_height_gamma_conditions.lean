-- Prove2me | Theorems.hex_81.hex_e8.Thm_GlobalTheory_T_senWeights_close_of_height_gamma_conditions
-- name    : GlobalTheory.T.senWeights_close_of_height_gamma_conditions
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:11:32.161845+00:00
-- url     : https://prove2.me/theorems/81e88bf2-cd87-51a1-a64b-4ddba038dbff
-- title:
--   T: sen Weights close of height gamma conditions
-- statement:
--   The T construction uses the sen Weights close of height gamma conditions property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SenWeightsCloseOfHeightGammaConditionsStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SenWeightsCloseOfHeightGammaConditionsStatement.lean#L8-L9

import Mathlib
import Definitions.hex_79.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SenWeightsCloseOfHeightGammaConditions
import Definitions.hex_d6.hex_78.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistedModelAdmissibleCocycles
import Definitions.hex_d9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_OnePlusPowerAssembly
import Definitions.hex_b2.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SenWeightsCloseOfHeightGammaConditionsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models
open scoped LaurentSeries PowerSeries
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.senWeights_close_of_height_gamma_conditions : ∀ {k : Type} [Field k] {l n m : ℕ} [Fact l.Prime] [CharP k l] [NeZero n] {R : RingPG k l} (D : ModPG R n (Vc k m)) {r : ℕ} (Dt : TopData n r) (N₁ N₂ : Lats k n m), ABC D Dt.w Dt.wst N₁ → ABC D Dt.w Dt.wst N₂ → ∀ i y, sen (D.γ i) (N₂ i) y ≠ 0 → ∃ j : ℤ, |j| ≤ Dt.sg l i ∧ sen (D.γ i) (N₁ i) (y + j) ≠ 0 := by sorry
