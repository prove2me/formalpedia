-- Prove2me | Theorems.hex_ae.hex_26.Thm_GlobalTheory_CompanionTheory_SW_HermCoord_sum_tri
-- name    : GlobalTheory.CompanionTheory.SW.HermCoord.sum_tri
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:23:44.951727+00:00
-- url     : https://prove2.me/theorems/ae2641b4-fb02-57af-80f5-60d68072ef76
-- title:
--   Herm Coord: sum tri
-- statement:
--   The Herm Coord construction uses the sum tri property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsSelfdualMeasureHermitianAdeles.lean#L229-L260
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsSelfdualMeasureHermitianAdeles.lean#L229-L260

import Mathlib
import Definitions.hex_fc.hex_42.Def_Formalism_UnipotentAdelicQuotients_SiegelWeilUnitaryConvergent
import Definitions.hex_ec.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsSelfDualForm
import Definitions.hex_3b.hex_30.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRing
import Definitions.hex_0f.hex_29.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRingStatement
import Definitions.hex_2e.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsSelfdualMeasureHermitianAdeles
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.HermCoord
open HeckeCharacterZeroLocus.SiegelWeilU NumberField MeasureTheory Topology
open scoped TensorProduct
variable {F E : Type} [Field F] [Field E] [Algebra F E] (R : Type) [CommRing R] [Algebra F R]
  (b : Module.Basis (Fin 2) F E) {n : ℕ}
variable {R b} {σ : E →ₐ[F] E} {D : F}
omit [Algebra F R]

theorem GlobalTheory.CompanionTheory.SW.HermCoord.sum_tri (P Q : Fin n → Fin n → R) (hP : ∀ i j, P i j = P j i) (hQ : ∀ i j, Q i j = Q j i)
    (hd : ∀ i, Q i i = 0) :
    ∑ i, ∑ j, (P i j + Q i j) =
      ∑ i, ∑ j, (if i = j then P i j else if i < j then 2 * P i j else 2 * Q i j) := by sorry
