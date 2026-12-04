-- Prove2me | Theorems.hex_5c.hex_54.Thm_GlobalTheory_CompanionTheory_WeilSiegel_Inf0_FreeVec_eq_coord
-- name    : GlobalTheory.CompanionTheory.WeilSiegel.Inf0.FreeVec.eq_coord
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T16:19:13.479126+00:00
-- url     : https://prove2.me/theorems/5c54b7a9-824e-5ee1-be93-a4eef57c68d1
-- title:
--   Free Vec: eq coord
-- statement:
--   The Free Vec construction uses the eq coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ArchimedeanRankOneFreeOfPlaces.lean#L51-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ArchimedeanRankOneFreeOfPlaces.lean#L51-L58

import Mathlib
import Definitions.hex_26.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HypOneZeroZero
import Definitions.hex_3c.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoreR
import Definitions.hex_43.hex_97.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_GaussQ
import Definitions.hex_f4.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ComplexCoordinatesExistAtInfinity
import Definitions.hex_c1.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanRankOneFreeOfPlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.WeilSiegel.Inf0 GlobalTheory.CompanionTheory.SW.BB
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilSiegel GlobalTheory.CompanionTheory.WeilSiegel.Inf0 GlobalTheory.CompanionTheory.WeilSiegel.Inf0.FreeVec
open GlobalTheory.CompanionTheory.SiegelND.Integ.Arch.CoordCM

theorem GlobalTheory.CompanionTheory.WeilSiegel.Inf0.FreeVec.eq_coord {F E R : Type} [Field F] [Field E] [Algebra F E] [CommRing R] [Algebra F R]
    (b : Module.Basis (Fin 2) F E) (y : R ⊗[F] E) :
    y = (Algebra.TensorProduct.basis R b).repr y 0 ⊗ₜ[F] b 0 +
      (Algebra.TensorProduct.basis R b).repr y 1 ⊗ₜ[F] b 1 := by sorry
