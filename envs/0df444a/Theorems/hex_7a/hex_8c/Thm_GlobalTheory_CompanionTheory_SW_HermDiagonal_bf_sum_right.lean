-- Prove2me | Theorems.hex_7a.hex_8c.Thm_GlobalTheory_CompanionTheory_SW_HermDiagonal_bf_sum_right
-- name    : GlobalTheory.CompanionTheory.SW.HermDiagonal.bf_sum_right
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:14:10.772494+00:00
-- url     : https://prove2.me/theorems/7a8c6d5b-bdeb-5891-abf9-2aa085a82c1d
-- title:
--   Herm Diagonal: bf sum right
-- statement:
--   The Herm Diagonal construction uses the bf sum right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/HermitianDiagonalizeOverReducedTensor.lean#L131-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/HermitianDiagonalizeOverReducedTensor.lean#L131-L136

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

theorem GlobalTheory.CompanionTheory.SW.HermDiagonal.bf_sum_right {κ : Type} (T : Finset κ) (S : Matrix ι ι A) (x : ι → A) (f : κ → ι → A) :
    bf s S x (∑ k ∈ T, f k) = ∑ k ∈ T, bf s S x (f k) := by sorry
