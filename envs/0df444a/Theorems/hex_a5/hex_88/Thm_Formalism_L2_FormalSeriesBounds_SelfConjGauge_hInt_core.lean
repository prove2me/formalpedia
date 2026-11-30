-- Prove2me | Theorems.hex_a5.hex_88.Thm_Formalism_L2_FormalSeriesBounds_SelfConjGauge_hInt_core
-- name    : Formalism.L2.FormalSeriesBounds.SelfConjGauge.hInt_core
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T23:19:24.688127+00:00
-- url     : https://prove2.me/theorems/a588726e-bd65-5f78-a61e-ec3641ffee2d
-- title:
--   Self Conj Gauge: h Int core
-- statement:
--   The Self Conj Gauge construction uses the h Int core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PsOfIntS.lean#L131-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PsOfIntS.lean#L131-L147

import Definitions.hex_4a.hex_d6.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffFirstPairingLinear
import Definitions.hex_89.hex_99.Def_Formalism_SharpRestriction_GrowthBounds_PsOfIntS
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X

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

theorem Formalism.L2.FormalSeriesBounds.SelfConjGauge.hInt_core [CharZero C] (V : VF C) (X : RawChart C d I κ) (hBi : BiInt X V) (ζ : C) (hζ : ζ ^ V.l = 1)
    (n : ℕ) (hn : 0 < n) (γ δ c : κ → PowerSeries C) (hγ : IsCv V γ) (hδ : IsCv V δ) (hc : IsCv V c)
    (hN : NormRel X V.l n ζ γ δ) :
    IntS V (Formalism.IncomingBounds.mvExp (∑ k ∈ Finset.range V.l, HH X (rc (ζ ^ k) γ) c - HH X (pw n δ) c)) ∧
      IntS V (Formalism.IncomingBounds.mvExp (∑ k ∈ Finset.range V.l, HH X c (rc (ζ ^ k) γ) - HH X c (pw n δ))) := by sorry
