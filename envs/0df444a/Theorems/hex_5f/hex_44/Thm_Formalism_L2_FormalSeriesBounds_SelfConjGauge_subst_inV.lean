-- Prove2me | Theorems.hex_5f.hex_44.Thm_Formalism_L2_FormalSeriesBounds_SelfConjGauge_subst_inV
-- name    : Formalism.L2.FormalSeriesBounds.SelfConjGauge.subst_inV
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T23:19:34.705239+00:00
-- url     : https://prove2.me/theorems/5f444d16-cb76-547c-820b-3231a7b51afd
-- title:
--   Self Conj Gauge: subst in V
-- statement:
--   The Self Conj Gauge construction uses the subst in V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PsOfIntS.lean#L88-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PsOfIntS.lean#L88-L94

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

theorem Formalism.L2.FormalSeriesBounds.SelfConjGauge.subst_inV (j : Fin 2) {x : κ → PowerSeries C} (hx : ∀ i, PowerSeries.constantCoeff (x i) = 0)
    (F : MvPowerSeries κ C) :
    MvPowerSeries.subst (fun i => inV j (x i)) F = inV j (alongCv x F) := by sorry
