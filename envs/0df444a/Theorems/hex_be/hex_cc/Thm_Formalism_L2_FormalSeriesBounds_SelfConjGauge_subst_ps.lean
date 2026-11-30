-- Prove2me | Theorems.hex_be.hex_cc.Thm_Formalism_L2_FormalSeriesBounds_SelfConjGauge_subst_ps
-- name    : Formalism.L2.FormalSeriesBounds.SelfConjGauge.subst_ps
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T23:20:51.354257+00:00
-- url     : https://prove2.me/theorems/becc8f9c-4f0e-4c9d-b577-35d9fb2d7991
-- title:
--   Self Conj Gauge: subst ps
-- statement:
--   The Self Conj Gauge construction uses the subst ps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PsOfIntS.lean#L56-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PsOfIntS.lean#L56-L61

import Definitions.hex_4a.hex_d6.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffFirstPairingLinear
import Definitions.hex_89.hex_99.Def_Formalism_SharpRestriction_GrowthBounds_PsOfIntS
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
open Formalism.L2.FormalSeriesBounds.SelfConjGauge
variable {C : Type} [Field C] {d : ℕ} {I : Fin 2 → Type} [∀ g, Fintype (I g)] {κ : Type} [Fintype κ]
variable {V : VF C}

theorem Formalism.L2.FormalSeriesBounds.SelfConjGauge.subst_ps {τ : Type} {a : MvPowerSeries τ C} (ha : MvPowerSeries.constantCoeff a = 0)
    (hai : IntS V a) {f : PowerSeries C} (hf0 : PowerSeries.constantCoeff f = 0)
    (hf : ∀ n, V.Ge 0 (PowerSeries.coeff n f)) :
    MvPowerSeries.constantCoeff (PowerSeries.subst a f) = 0 ∧ IntS V (PowerSeries.subst a f) := by sorry
