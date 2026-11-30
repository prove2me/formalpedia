-- Prove2me | Theorems.hex_63.hex_a5.Thm_Formalism_L2_FormalSeriesBounds_SelfConjCharts_gen_pw
-- name    : Formalism.L2.FormalSeriesBounds.SelfConjCharts.gen_pw
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T23:42:23.101723+00:00
-- url     : https://prove2.me/theorems/63a58d30-8f64-59ee-857c-49c472f09f77
-- title:
--   Self Conj Charts: gen pw
-- statement:
--   The Self Conj Charts construction uses the gen pw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/GenIntSPsubst.lean#L45-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/GenIntSPsubst.lean#L45-L55

import Definitions.hex_be.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_PowerSeriesFrobeniusCongruence
import Definitions.hex_87.hex_b2.Def_Formalism_LocalToGlobal_CharacterGerms_SubstSubst
import Definitions.hex_54.hex_ce.Def_Formalism_SharpRestriction_GrowthBounds_GenIntSPsubst
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds
open Formalism.L2.FormalSeriesBounds.SelfConjCharts
variable {C : Type} [Field C]
variable {V : VF C}

theorem Formalism.L2.FormalSeriesBounds.SelfConjCharts.gen_pw {N : ℕ} (hN : 0 < N) {f : PowerSeries C}
    (hf : PowerSeries.constantCoeff f = 0 ∧ ∀ m, V.Ge 0 (PowerSeries.coeff m f)) :
    PowerSeries.constantCoeff (PowerSeries.subst ((PowerSeries.X : PowerSeries C) ^ N) f) = 0 ∧
      ∀ m, V.Ge 0 (PowerSeries.coeff m (PowerSeries.subst ((PowerSeries.X : PowerSeries C) ^ N) f)) := by sorry
