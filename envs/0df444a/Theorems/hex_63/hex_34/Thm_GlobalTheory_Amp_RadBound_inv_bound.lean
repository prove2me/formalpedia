-- Prove2me | Theorems.hex_63.hex_34.Thm_GlobalTheory_Amp_RadBound_inv_bound
-- name    : GlobalTheory.Amp.RadBound.inv_bound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T23:24:56.180835+00:00
-- url     : https://prove2.me/theorems/63346001-5704-5611-845b-ff441586a852
-- title:
--   Rad Bound: inv bound
-- statement:
--   The Rad Bound construction uses the inv bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RadicalCoordinatesBoundedMajorantLengths.lean#L108-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RadicalCoordinatesBoundedMajorantLengths.lean#L108-L156

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_6a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicLeviEmbeddingHomomorphismProperties
import Definitions.hex_68.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicStabilizerRadicalStructure
import Definitions.hex_2e.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MajorantFlagLengthsInvarianceTorusPositivity
import Definitions.hex_bf.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramSchmidtLengths
import Definitions.hex_c7.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormalFormFlagZeroMiddleInverseMinorOrthogonal
import Definitions.hex_fa.hex_2e.Def_Formalism_FlagUnipotentLattices_CardSubgroupsOfIndexLe
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_51.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RadicalCoordinatesBoundedMajorantLengths
import Theorems.hex_d0.hex_bf.Thm_GlobalTheory_Amp_GramFlag_eucl_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.RadBound
open GlobalTheory.Amp.GramFlag (eucl_eq)

theorem GlobalTheory.Amp.RadBound.inv_bound {r : ℕ} (N : Matrix (Fin r) (Fin r) ℂ) (a : Fin r → ℝ) (ha : ∀ b, 0 < a b) (R De : ℝ)
    (hR : 1 ≤ R) (hal : ∀ b, (a b)⁻¹ ≤ R) (hN : ∀ b, eucl (fun d => (a d : ℂ) * N d b) ≤ R)
    (hdet : N.det ≠ 0) (hDe : ‖N.det‖⁻¹ ≤ De) :
    (∀ i j, ‖N⁻¹ i j‖ ≤ R ^ (2 * r - 2) * De) ∧ ∀ c, a c ≤ R ^ (2 * r - 1) * De := by sorry
