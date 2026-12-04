-- Prove2me | Theorems.hex_bb.hex_48.Thm_GlobalTheory_Pst_EnlargeCoeff_exists_decomp
-- name    : GlobalTheory.Pst.EnlargeCoeff.exists_decomp
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:40:33.278786+00:00
-- url     : https://prove2.me/theorems/bb48cb37-abd3-5358-9cc6-86a5171ca617
-- title:
--   Enlarge Coeff: exists decomp
-- statement:
--   The Enlarge Coeff construction uses the exists decomp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CharpolyWeilDelignePotSemistableEnlargeCoefficie.lean#L195-L218
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CharpolyWeilDelignePotSemistableEnlargeCoefficie.lean#L195-L218

import Mathlib
import Definitions.hex_f7.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteDimensionalWdSpace
import Definitions.hex_b3.hex_04.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CommuteIsNilpotentOfUnipotent
import Definitions.hex_9a.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinrankLetterHomComp
import Definitions.hex_20.hex_21.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CharpolyWeilDelignePotSemistableEnlargeCoefficie
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial GlobalTheory.Pst
open GlobalTheory.WeilDeligne TensorProduct Module Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory GlobalTheory.Pst GlobalTheory.Pst.EnlargeCoeff
variable {l : ℕ} [Fact l.Prime] {L₁ L₂ : FinExt l} (hL : L₁.1 ≤ L₂.1) {m : ℕ}

theorem GlobalTheory.Pst.EnlargeCoeff.exists_decomp : ∃ (n : ℕ) (b : Fin n → ↥L₂.1) (π : Fin n → (Fin m → ↥L₂.1) →ₗ[ℚ_[l]] (Fin m → ↥L₁.1)),
    (∀ j (M : Matrix (Fin m) (Fin m) ↥L₁.1) v,
      π j ((M.map (IntermediateField.inclusion hL)).mulVec v) = M.mulVec (π j v)) ∧
    ∀ v, ∑ j, b j • incV hL m (π j v) = v := by sorry
