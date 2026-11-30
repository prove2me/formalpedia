-- Prove2me | Theorems.hex_8c.hex_2a.Thm_Formalism_L2_FormalSeriesBounds_SelfConjGauge_log_rel
-- name    : Formalism.L2.FormalSeriesBounds.SelfConjGauge.log_rel
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T23:20:07.880828+00:00
-- url     : https://prove2.me/theorems/8c2a09ac-88ba-53ea-b1f2-6820d0277c62
-- title:
--   Self Conj Gauge: log rel
-- statement:
--   The Self Conj Gauge construction uses the log rel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PsOfIntS.lean#L103-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PsOfIntS.lean#L103-L127

import Definitions.hex_4a.hex_d6.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffFirstPairingLinear
import Definitions.hex_89.hex_99.Def_Formalism_SharpRestriction_GrowthBounds_PsOfIntS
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
open Formalism.L2.FormalSeriesBounds.SelfConjGauge
variable {C : Type} [Field C] {d : ℕ} {I : Fin 2 → Type} [∀ g, Fintype (I g)] {κ : Type} [Fintype κ]
variable {V : VF C}

theorem Formalism.L2.FormalSeriesBounds.SelfConjGauge.log_rel (X : RawChart C d I κ) (j : Fin 2) {l n : ℕ} (hn : 0 < n) {ζ : C} {γ δ : κ → PowerSeries C}
    (hγ : ∀ i, PowerSeries.constantCoeff (γ i) = 0) (hδ : ∀ i, PowerSeries.constantCoeff (δ i) = 0)
    (hN : NormRel X l n ζ γ δ) (i : κ) :
    MvPowerSeries.subst (fun i => inV j (pw n δ i)) (X.lg i) =
      ∑ k ∈ Finset.range l, MvPowerSeries.subst (fun i => inV j (rc (ζ ^ k) γ i)) (X.lg i) := by sorry
