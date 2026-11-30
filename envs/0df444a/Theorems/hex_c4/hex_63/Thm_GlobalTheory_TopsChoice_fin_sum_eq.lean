-- Prove2me | Theorems.hex_c4.hex_63.Thm_GlobalTheory_TopsChoice_fin_sum_eq
-- name    : GlobalTheory.TopsChoice.fin_sum_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:02:43.353791+00:00
-- url     : https://prove2.me/theorems/c4634d75-e1ed-51d6-b878-1a0e888e4bd2
-- title:
--   Tops Choice: fin sum eq
-- statement:
--   The Tops Choice construction uses the fin sum eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/BernEqProd.lean#L94-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/BernEqProd.lean#L94-L124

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
open Classical

theorem GlobalTheory.TopsChoice.fin_sum_eq (n : ℕ) (δ : ℝ) (i₀ : Fin n) (A : Finset ℕ → Prop) :
    (∑ S : Finset (Fin n), if i₀ ∈ S ∧ A (S.map Fin.valEmbedding) then bern δ S else 0) =
      Formalism.G0.condProbAt n δ i₀ A * δ := by sorry
