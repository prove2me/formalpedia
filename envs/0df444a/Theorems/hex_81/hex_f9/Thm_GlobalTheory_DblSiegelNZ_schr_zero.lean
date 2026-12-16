-- Prove2me | Theorems.hex_81.hex_f9.Thm_GlobalTheory_DblSiegelNZ_schr_zero
-- name    : GlobalTheory.DblSiegelNZ.schr_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T05:07:40.535597+00:00
-- url     : https://prove2.me/theorems/81f96b36-8189-526c-a854-4f12cf4b5efb
-- title:
--   Dbl Siegel NZ: schr zero
-- statement:
--   The Dbl Siegel NZ construction uses the schr zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlanePairVacuum.lean#L29-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlanePairVacuum.lean#L29-L32

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_70.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AveragedIntegralFunctional
import Definitions.hex_25.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledDarbouxCoordsCompat
import Definitions.hex_2f.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlanePairRestrictionAltBis
import Definitions.hex_82.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdeleVectorHaarExistsStatement
import Definitions.hex_db.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfAdelicFourierSeparatingCharsVanishStatement
import Definitions.hex_61.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairAdaptedProjectionExistsStatement
import Definitions.hex_e3.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerFunctionalContinuousStatement
import Definitions.hex_99.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlanePairVacuum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory GlobalTheory.DblSiegelNZ

theorem GlobalTheory.DblSiegelNZ.schr_zero {R : Type} [CommRing R] [Invertible (2 : R)] (ψ : AddChar R ℂ) {κ : Type} [Fintype κ]
    (φ : (κ → R) → ℂ) : schr ψ 0 φ = φ := by sorry
