-- Prove2me | Theorems.hex_83.hex_d3.Thm_GlobalTheory_CompanionTheory_SW_RankOneSiegelWeil_Box_cK_tmul_mul
-- name    : GlobalTheory.CompanionTheory.SW.RankOneSiegelWeil.Box.cK_tmul_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:50:16.861827+00:00
-- url     : https://prove2.me/theorems/83d34d90-12ab-5a05-94ae-36a2c2935bdf
-- title:
--   Box: c K tmul mul
-- statement:
--   The Box construction uses the c K tmul mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ThetaTestFunctionRayAsymptotic.lean#L18-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ThetaTestFunctionRayAsymptotic.lean#L18-L23

import Mathlib
import Definitions.hex_a7.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OfE
import Definitions.hex_ee.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaTestFunctionRayAsymptotic
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology Filter PositivityTheory.Rg.Base1 GroundTheory.Global GlobalTheory.CompanionTheory.SW.RankOneSiegelWeil
open scoped TensorProduct ENNReal NNReal Matrix Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.RankOneSiegelWeil GlobalTheory.CompanionTheory.SW.RankOneSiegelWeil.Box
open GlobalTheory.CompanionTheory.SW.WBox (cK)
variable {F E : Type} [Field F] [Field E] [Algebra F E] {R : Type} [CommRing R] [Algebra F R] {d : ℕ}
  (b : Module.Basis (Fin d) F E)

theorem GlobalTheory.CompanionTheory.SW.RankOneSiegelWeil.Box.cK_tmul_mul (r : R) (y : R ⊗[F] E) (k : Fin d) :
    cK R b ((r ⊗ₜ[F] (1 : E)) * y) k = r * cK R b y k := by sorry
