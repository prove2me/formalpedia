-- Prove2me | Theorems.hex_5c.hex_94.Thm_GlobalTheory_CompanionTheory_SW_HermCoord_rc_mul
-- name    : GlobalTheory.CompanionTheory.SW.HermCoord.rc_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:24:03.37367+00:00
-- url     : https://prove2.me/theorems/5c94aa9f-a5b8-5f18-8ac9-fcc4aafe3c43
-- title:
--   Herm Coord: rc mul
-- statement:
--   The Herm Coord construction uses the rc mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsSelfdualMeasureHermitianAdeles.lean#L223-L226
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsSelfdualMeasureHermitianAdeles.lean#L223-L226

import Mathlib
import Definitions.hex_fc.hex_42.Def_Formalism_UnipotentAdelicQuotients_SiegelWeilUnitaryConvergent
import Definitions.hex_ec.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsSelfDualForm
import Definitions.hex_3b.hex_30.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRing
import Definitions.hex_0f.hex_29.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRingStatement
import Definitions.hex_2e.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsSelfdualMeasureHermitianAdeles
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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

theorem GlobalTheory.CompanionTheory.SW.HermCoord.rc_mul (hb0 : b 0 = 1) (hD : b 1 * b 1 = algebraMap F E D) (y z : R ⊗[F] E) :
    rc R b (y * z) 0 = rc R b y 0 * rc R b z 0 + algebraMap F R D * (rc R b y 1 * rc R b z 1) := by sorry
