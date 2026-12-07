-- Prove2me | Theorems.hex_ad.hex_53.Thm_GlobalTheory_CompanionTheory_SW_RankOneSiegelWeil_UnitBd_isCompact_box
-- name    : GlobalTheory.CompanionTheory.SW.RankOneSiegelWeil.UnitBd.isCompact_box
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:48:20.342281+00:00
-- url     : https://prove2.me/theorems/ad536cea-d9a5-53e3-a3d5-cb933bd04c5a
-- title:
--   Unit Bd: is Compact box
-- statement:
--   The Unit Bd construction uses the is Compact box property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankOneThetaIntegralRayFormula.lean#L88-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankOneThetaIntegralRayFormula.lean#L88-L96

import Mathlib
import Definitions.hex_a7.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OfE
import Definitions.hex_2f.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaTestFunctionRayAsymptoticStatement
import Definitions.hex_7b.hex_21.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RayNormAndModuleFormulaStatement
import Definitions.hex_28.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankOneThetaIntegralRayFormula
import Theorems.hex_bd.hex_08.Thm_GlobalTheory_CompanionTheory_SW_Glue_isCompact_box
import Theorems.hex_1b.hex_07.Thm_GroundTheory_Automorphic_GodementSectionLocal_isCompact_box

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.RankOneSiegelWeil GlobalTheory.CompanionTheory.SW.RankOneSiegelWeil.UnitBd

theorem GlobalTheory.CompanionTheory.SW.RankOneSiegelWeil.UnitBd.isCompact_box {F : Type} [Field F] [NumberField F] (hF : IsTotallyReal F) (ι : Type) (ρ : ℝ) :
    IsCompact (box F ι ρ) := by sorry
