-- Prove2me | Theorems.hex_b7.hex_c8.Thm_GlobalTheory_T_besselModelUnitaryGroup_opNorm_properties
-- name    : GlobalTheory.T.besselModelUnitaryGroup_opNorm_properties
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T04:59:22.291057+00:00
-- url     : https://prove2.me/theorems/b7c80f89-92b4-5afd-8157-42a7130bebef
-- title:
--   T: bessel Model Unitary Group op Norm properties
-- statement:
--   The T construction uses the bessel Model Unitary Group op Norm properties property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselModelUnitaryGroupOpNormPropertiesStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselModelUnitaryGroupOpNormPropertiesStatement.lean#L7-L8

import Mathlib
import Definitions.hex_4b.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselModelUnitaryGroupOpNormProperties
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_0d.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselModelUnitaryGroupOpNormPropertiesStatement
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

theorem GlobalTheory.T.besselModelUnitaryGroup_opNorm_properties : ∀ (k r : ℕ) , (∀ g ∈ GG k r, opn g⁻¹ = opn g ∧ 1 ≤ opn g) ∧ (∀ x y : Mat k r, opn (x * y) ≤ opn x * opn y) ∧ Continuous (fun x : Mat k r => opn x) ∧ (∀ (x : Mat k r) i j, ‖x i j‖ ≤ opn x) ∧ (∀ (x : Mat k r) (v : Fin (2 * r + k + 1) → ℂ), eucl (x *ᵥ v) ≤ opn x * eucl v) ∧ (∀ u v : Fin (2 * r + k + 1) → ℂ, ‖herm (Hpk k r) u v‖ ≤ eucl u * eucl v) ∧ (∀ x ∈ GG k r, ∀ y ∈ GG k r, opn x / opn y ≤ opn (x * y) ∧ opn y / opn x ≤ opn (x * y)) ∧ (∀ x : Mat k r, opn x ≤ Real.sqrt (Formalism.REAL.hs x) ∧ Real.sqrt (Formalism.REAL.hs x) ≤ ((2 * r + k + 1 : ℕ) : ℝ) * opn x) := by sorry
