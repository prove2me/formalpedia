-- Prove2me | Theorems.hex_8f.hex_8a.Thm_GlobalTheory_T_stabilizer_measure_normalisation_symm
-- name    : GlobalTheory.T.stabilizer_measure_normalisation_symm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T14:29:42.621545+00:00
-- url     : https://prove2.me/theorems/8f8aa68d-b335-5d96-94b9-73fd9f22df67
-- title:
--   T: stabilizer measure normalisation symm
-- statement:
--   The T construction uses the stabilizer measure normalisation symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/StabilizerMeasureNormalisationSymmStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/StabilizerMeasureNormalisationSymmStatement.lean#L7-L8

import Mathlib
import Definitions.hex_d4.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StabilizerMeasureNormalisationSymm
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_9b.hex_73.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StabilizerMeasureNormalisationSymmStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.stabilizer_measure_normalisation_symm : ∀ (k r j : ℕ) (hj : j ≤ r) (z z' : (Fin (2 * r + k + 1) → ℂ)), ∀ (γ : Mat k r) (s : ℝ) (μR : Measure (Mt k r)), 0 < s → IsNormalFormStabilizerMeasure k r hj z z' γ s μR → γ ∈ GG k r ∧ IsClosedSub k r (Rset k r γ) ∧ IsHaarOn (Rset k r γ) μR ∧ IsUnimod (Rset k r γ) μR ∧ IsNormalFormStabilizerMeasure k r hj z' z γ⁻¹ s (μR.map (conjM γ)) ∧ 0 < Dj k r hj z z' γ ∧ Dj k r hj z' z γ⁻¹ = Dj k r hj z z' γ ∧ ∀ De, DeOK k r z z' γ De → DeOK k r z' z γ⁻¹ De := by sorry
