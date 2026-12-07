-- Prove2me | Theorems.hex_6c.hex_dc.Thm_GlobalTheory_CompanionTheory_SW_RankOneSiegelWeil_UnitScale_sigR_sigR
-- name    : GlobalTheory.CompanionTheory.SW.RankOneSiegelWeil.UnitScale.sigR_sigR
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:48:01.604826+00:00
-- url     : https://prove2.me/theorems/6cdcd14d-f3a2-5ada-950f-db48f31fe0be
-- title:
--   Unit Scale: sig R sig R
-- statement:
--   The Unit Scale construction uses the sig R sig R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalHaarScalingTensorUnits.lean#L44-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalHaarScalingTensorUnits.lean#L44-L49

import Mathlib
import Definitions.hex_a7.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OfE
import Definitions.hex_57.hex_7b.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_FactorConjugationCancel
import Definitions.hex_1d.hex_df.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalHaarScalingTensorUnits
import Theorems.hex_aa.hex_97.Thm_GlobalTheory_CompanionTheory_SW_BB_InfDens_sigR_sigR
import Theorems.hex_86.hex_59.Thm_GlobalTheory_CompanionTheory_SW_GoodIso_sigR_sigR
import Theorems.hex_bc.hex_e3.Thm_GlobalTheory_CompanionTheory_SW_HaarCoord_sigR_sigR
import Theorems.hex_29.hex_4e.Thm_GlobalTheory_CompanionTheory_SW_HermTop_sigR_sigR
import Theorems.hex_ac.hex_03.Thm_GlobalTheory_GaugeEx_SdInf_sigR_sigR
import Theorems.hex_87.hex_9b.Thm_GlobalTheory_GaussMean_OneVec_sigR_sigR
import Theorems.hex_41.hex_aa.Thm_GlobalTheory_SelfDualLatticeCompare_sigR_sigR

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.RankOneSiegelWeil GlobalTheory.CompanionTheory.SW.RankOneSiegelWeil.UnitScale
open GlobalTheory.CompanionTheory.SW.WBox (cK eW)

theorem GlobalTheory.CompanionTheory.SW.RankOneSiegelWeil.UnitScale.sigR_sigR {F E : Type} [Field F] [Field E] [Algebra F E] (R : Type) [CommRing R] [Algebra F R]
    (σ : E →ₐ[F] E) (hσ : ∀ x, σ (σ x) = x) (z : R ⊗[F] E) : sigR R σ (sigR R σ z) = z := by sorry
