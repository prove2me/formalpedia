-- Prove2me | Theorems.hex_8b.hex_aa.Thm_Formalism_L2_FormalSeriesBounds_SelfConjGauge_pw_cv
-- name    : Formalism.L2.FormalSeriesBounds.SelfConjGauge.pw_cv
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T23:19:32.223911+00:00
-- url     : https://prove2.me/theorems/8baa3895-6325-57ae-aee1-e7afcfd18b84
-- title:
--   Self Conj Gauge: pw cv
-- statement:
--   The Self Conj Gauge construction uses the pw cv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PsOfIntS.lean#L78-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PsOfIntS.lean#L78-L86

import Definitions.hex_4a.hex_d6.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffFirstPairingLinear
import Definitions.hex_89.hex_99.Def_Formalism_SharpRestriction_GrowthBounds_PsOfIntS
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
open Formalism.L2.FormalSeriesBounds.SelfConjGauge
variable {C : Type} [Field C] {d : ℕ} {I : Fin 2 → Type} [∀ g, Fintype (I g)] {κ : Type} [Fintype κ]
variable {V : VF C}

theorem Formalism.L2.FormalSeriesBounds.SelfConjGauge.pw_cv {n : ℕ} (hn : 0 < n) {δ : κ → PowerSeries C} (hδ : IsCv V δ) : IsCv V (pw n δ) := by sorry
