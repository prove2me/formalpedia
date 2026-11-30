-- Prove2me | Theorems.hex_d8.hex_2c.Thm_GlobalTheory_CompanionTheory_SW_HermDiagonal_exists_unit_comb
-- name    : GlobalTheory.CompanionTheory.SW.HermDiagonal.exists_unit_comb
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:14:25.36765+00:00
-- url     : https://prove2.me/theorems/d82ce177-c03c-5d74-8792-b4c3b6e80d85
-- title:
--   Herm Diagonal: exists unit comb
-- statement:
--   The Herm Diagonal construction uses the exists unit comb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/HermitianDiagonalizeOverReducedTensor.lean#L33-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/HermitianDiagonalizeOverReducedTensor.lean#L33-L63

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
variable {B : Type} [CommRing B]
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.CompanionTheory.SW.HermDiagonal.exists_unit_comb [Finite (MaximalSpectrum B)] (i0 : ι) (x l : ι → B)
    (h : ∑ i, l i * x i = 1) : ∃ c : ι → B, c i0 = 1 ∧ IsUnit (∑ i, c i * x i) := by sorry
