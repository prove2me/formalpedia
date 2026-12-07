-- Prove2me | Theorems.hex_91.hex_87.Thm_GlobalTheory_CompanionTheory_SW_RankOneSiegelWeil_ideleModule_eq_md_of_isNm
-- name    : GlobalTheory.CompanionTheory.SW.RankOneSiegelWeil.ideleModule_eq_md_of_isNm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:51:54.4956+00:00
-- url     : https://prove2.me/theorems/9187d876-1f15-5c26-a77a-8d679402be6a
-- title:
--   Rank One Siegel Weil: idele Module eq md of is Nm
-- statement:
--   The Rank One Siegel Weil construction uses the idele Module eq md of is Nm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IdeleModuleEqNormModule.lean#L10-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IdeleModuleEqNormModule.lean#L10-L22

import Mathlib
import Definitions.hex_a7.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OfE
import Definitions.hex_5e.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdeleModuleConjugationInvariantStatement
import Definitions.hex_69.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdeleModuleBaseChangeSqStatement
import Definitions.hex_28.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdeleModuleEqNormModule
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology Filter PositivityTheory.Rg.Base1 GroundTheory.Global GlobalTheory.CompanionTheory.SW.RankOneSiegelWeil
open scoped TensorProduct ENNReal NNReal Matrix Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.RankOneSiegelWeil

theorem GlobalTheory.CompanionTheory.SW.RankOneSiegelWeil.ideleModule_eq_md_of_isNm : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (x : (AF F ⊗[F] E)ˣ) (n : (AF F)ˣ), IsNm σ x n → (IdeleGroup.ideleModule E (GroundTheory.BlockD.ThmBHecke.ideleEquiv F E x) : ℝ) = md n := by sorry
