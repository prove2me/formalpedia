-- Prove2me | Theorems.hex_6f.hex_4f.Thm_GlobalTheory_CompanionTheory_SW_RankOneSiegelWeil_actW_rat_one
-- name    : GlobalTheory.CompanionTheory.SW.RankOneSiegelWeil.actW_rat_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:51:45.441495+00:00
-- url     : https://prove2.me/theorems/6f4fe3bd-40be-5ab3-be82-313b2d6f4851
-- title:
--   Rank One Siegel Weil: act W rat one
-- statement:
--   The Rank One Siegel Weil construction uses the act W rat one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankOneSiegelWeilThetaAverage.lean#L11-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankOneSiegelWeilThetaAverage.lean#L11-L18

import Mathlib
import Definitions.hex_a7.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OfE
import Definitions.hex_6c.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankOneSiegelWeilThetaAverage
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.RankOneSiegelWeil

theorem GlobalTheory.CompanionTheory.SW.RankOneSiegelWeil.actW_rat_one {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] (σ : E →ₐ[F] E)
    (J : Matrix (Fin 1) (Fin 1) E) (g : HA (AF F) σ J) (X : Fin 1 → Fin 1 → E) (a i : Fin 1) :
    actW (AF F) σ J g (ratTup (AF F) X) a i = (ue (AF F) σ J g : AF F ⊗[F] E) * inclR (AF F) (X a i) := by sorry
