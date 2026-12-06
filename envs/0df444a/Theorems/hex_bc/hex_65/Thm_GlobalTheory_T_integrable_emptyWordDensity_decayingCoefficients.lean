-- Prove2me | Theorems.hex_bc.hex_65.Thm_GlobalTheory_T_integrable_emptyWordDensity_decayingCoefficients
-- name    : GlobalTheory.T.integrable_emptyWordDensity_decayingCoefficients
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-05T19:10:22.837835+00:00
-- url     : https://prove2.me/theorems/bc652fd6-ae65-515c-9df1-4a87cacd7dc6
-- title:
--   T: integrable empty Word Density decaying Coefficients
-- statement:
--   The T construction uses the integrable empty Word Density decaying Coefficients property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/IntegrableEmptyWordDensityDecayingCoefficientsStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/IntegrableEmptyWordDensityDecayingCoefficientsStatement.lean#L7-L8

import Mathlib
import Definitions.hex_09.hex_73.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegrableEmptyWordDensityDecayingCoefficients
import Definitions.hex_06.hex_97.Def_Formalism_HermitianCurvature_StatementTBB
import Definitions.hex_d9.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_BesselIntegrals_BesselXiIntegrable
import Definitions.hex_db.hex_14.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegrableEmptyWordDensityDecayingCoefficientsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Wd Formalism.REAL Formalism.QuantumDeterminants MeasureTheory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.integrable_emptyWordDensity_decayingCoefficients : GlobalTheory.HCXi.BesselXiIntegrable → ∃ Cc : ℝ, ∀ (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (P : M.Par) (p : KB.Pl P Wp Wq) (H : B.Mat P.k P.r → (Wq →L[ℂ] Wp)) (A : ℝ), B.CkOn ⊤ (B.GV P.k P.r) H → (∀ m : ℕ, B.InCC A m H) → Cc * ((P.r : ℝ) + 1) ^ 4 * (2 * (P.r : ℝ) + P.k + 1) ^ 3 ≤ A → Integrable (fun c : Fin (P.r + 1) → ℂ => TBB.Ew p (fun _ => 1) H (P.r + 1) [] (TBB.bigPt P.r c)) := by sorry
