-- Prove2me | Theorems.hex_cd.hex_51.Thm_GlobalTheory_T_weil_formula_besselUnitary_integrable
-- name    : GlobalTheory.T.weil_formula_besselUnitary_integrable
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:52:55.619133+00:00
-- url     : https://prove2.me/theorems/cd51a148-d7de-5980-be1a-f06db5707453
-- title:
--   T: weil formula bessel Unitary integrable
-- statement:
--   The T construction uses the weil formula bessel Unitary integrable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/WeilFormulaBesselUnitaryIntegrableStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/WeilFormulaBesselUnitaryIntegrableStatement.lean#L7-L8

import Mathlib
import Definitions.hex_95.hex_83.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_WeilFormulaBesselUnitaryIntegrable
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_db.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_WeilFormulaBesselUnitaryIntegrableStatement
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.weil_formula_besselUnitary_integrable : ∀ (k r : ℕ) (S : Set (Mat k r)) (μG μS ν : Measure (Mt k r)), IsClosedSub k r S → IsHaarOn (GG k r) μG → IsHaarOn S μS → IsUnimod S μS → IsQuotMeas μG μS ν → SigmaFinite ν ∧ ν {x | Matrix.of x ∉ GG k r} = 0 ∧ μG = (ν.prod μS).map (fun p : Mt k r × Mt k r => lmulM (Matrix.of p.2) p.1) ∧ (∀ (B : Type) [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B] (f : Mt k r → B), Integrable f μG → Integrable (fun x => ∫ s, f (lmulM (Matrix.of s) x) ∂μS) ν ∧ ∫ x, f x ∂μG = ∫ x, (∫ s, f (lmulM (Matrix.of s) x) ∂μS) ∂ν) ∧ (∀ F : Mt k r → ENNReal, Measurable F → (∀ s ∈ S, ∀ x, F (lmulM s x) = F x) → ∀ y ∈ GG k r, ∫⁻ x, F (rmulM y x) ∂ν = ∫⁻ x, F x ∂ν) := by sorry
