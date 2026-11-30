-- Prove2me | Theorems.hex_77.hex_e7.Thm_GlobalTheory_TopsChoice_bern_eq_prod
-- name    : GlobalTheory.TopsChoice.bern_eq_prod
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:02:41.369443+00:00
-- url     : https://prove2.me/theorems/77e74d17-0418-519b-b15b-3fb9f8b01a38
-- title:
--   Tops Choice: bern eq prod
-- statement:
--   The Tops Choice construction uses the bern eq prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/BernEqProd.lean#L16-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/BernEqProd.lean#L16-L18

import Mathlib
import Definitions.hex_65.hex_75.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LFunctionPositiveConductorFourEight
import Definitions.hex_17.hex_19.Def_Formalism_GL3MeanSquares_PrimeCountAsymptoticInProgressions
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_58.hex_ea.Def_Formalism_SharpRestriction_GlobalSchurBounds_MainIn
import Definitions.hex_13.hex_d5.Def_Formalism_SharpRestriction_GlobalSchurBounds_ZetaZeroFreeRegion
import Definitions.hex_b8.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ChoiceOfTopsStatement
import Definitions.hex_cf.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ParameterInequalitiesGoodStatement
import Definitions.hex_2a.hex_79.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_BernEqProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.NT Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory Formalism.BasicNotions NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.TopsChoice
open Formalism.FrobeniusOrbits Finset

theorem GlobalTheory.TopsChoice.bern_eq_prod {α : Type} [Fintype α] [DecidableEq α] (δ : ℝ) (T : Finset α) :
    bern δ T = (∏ _a ∈ T, δ) * ∏ _a ∈ univ \ T, (1 - δ) := by sorry
