-- Prove2me | Theorems.hex_6e.hex_9a.Thm_P2M_Formalism_L2_FormalSeriesBounds_LogarithmSeriesLinearTerm_ex_lg_at__495c9da45091
-- name    : P2M_Formalism_L2_FormalSeriesBounds_LogarithmSeriesLinearTerm_ex_lg_at__495c9da45091
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T14:57:26.312112+00:00
-- url     : https://prove2.me/theorems/6e9ab650-c632-5b9f-9840-4a38cd596936
-- title:
--   P2 M Formalism L2 Formal Series Bounds Logarithm Series Linear Term ex lg at  495c9da45091: P2 M Formalism L2 Formal Series Bounds Logarithm Series Linear Term ex lg at  495c9da45091
-- statement:
--   The P2 M Formalism L2 Formal Series Bounds Logarithm Series Linear Term ex lg at  495c9da45091 construction uses the P2 M Formalism L2 Formal Series Bounds Logarithm Series Linear Term ex lg at  495c9da45091 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/FirstVanishingCore.lean#L29-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/FirstVanishingCore.lean#L29-L35

import Definitions.hex_29.hex_74.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffLMulCvFrob
import Definitions.hex_67.hex_c3.Def_Formalism_LocalToGlobal_CharacterGerms_FirstVanishingAt
import Definitions.hex_3f.hex_0d.Def_Formalism_LocalToGlobal_CharacterGerms_FirstVanishingCore
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.LogarithmSeriesLinearTerm
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ PartialDerivEval MaximalIdealCongruence
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}

theorem P2M_Formalism_L2_FormalSeriesBounds_LogarithmSeriesLinearTerm_ex_lg_at__495c9da45091 (Y : FBChart C V O dd) {τ : Type} (A : Fin dd → MvPowerSeries τ C)
    (hA : ∀ j, MvPowerSeries.constantCoeff (A j) = 0) (i : Fin dd) :
    MvPowerSeries.subst (fun j => MvPowerSeries.subst A (un1 (Y.lg j))) (un1 (Y.ex i)) = A i := by sorry

alias «Formalism».«L2».«FormalSeriesBounds».«LogarithmSeriesLinearTerm».«ex_lg_at'» := P2M_Formalism_L2_FormalSeriesBounds_LogarithmSeriesLinearTerm_ex_lg_at__495c9da45091
