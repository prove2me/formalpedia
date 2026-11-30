-- Prove2me | Theorems.hex_cd.hex_90.Thm_GlobalTheory_CompanionTheory_SW_HermDiagonal_entry_mem
-- name    : GlobalTheory.CompanionTheory.SW.HermDiagonal.entry_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:14:30.509745+00:00
-- url     : https://prove2.me/theorems/cd9095dc-9553-5a57-8141-432264b10802
-- title:
--   Herm Diagonal: entry mem
-- statement:
--   The Herm Diagonal construction uses the entry mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/HermitianDiagonalizeOverReducedTensor.lean#L156-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/HermitianDiagonalizeOverReducedTensor.lean#L156-L176

import Mathlib
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_0c.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OneVectorCcOfSiegelWeil
import Definitions.hex_b7.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnitaryOrbits_QuadFiniteDimensional
import Definitions.hex_75.hex_94.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_HermitianDiagonalizeOverReducedTensor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.HermDiagonal
open HeckeCharacterZeroLocus.SiegelWeilU Matrix
open scoped TensorProduct
variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A] (s : A →+* A)
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {s}

theorem GlobalTheory.CompanionTheory.SW.HermDiagonal.entry_mem (I : Ideal A) {θ : A} (hθ : IsUnit θ) (hsθ : s θ = -θ) (h2 : IsUnit (2 : A))
    (S : Matrix ι ι A) (hv : ∀ x, bf s S x x ∈ I) (i j : ι) : S i j ∈ I := by sorry
