-- Prove2me | Theorems.hex_6b.hex_9e.Thm_Formalism_ExponentWindows_E_IteratedPhiHomomorphisms_step4
-- name    : Formalism.ExponentWindows.E.IteratedPhiHomomorphisms.step4
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T21:31:39.15808+00:00
-- url     : https://prove2.me/theorems/6b9e3f97-378e-488a-91a2-175dbac8fb7b
-- title:
--   Iterated Phi Homomorphisms: step4
-- statement:
--   The Iterated Phi Homomorphisms construction uses the step4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/ArcLiftOfLocalizationData.lean#L249-L270
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/ArcLiftOfLocalizationData.lean#L249-L270

import Mathlib
import Definitions.hex_61.hex_ac.Def_Formalism_DistinguishedUnitIdeals_ArcLiftOfLocalizationData
import Definitions.hex_9d.hex_f8.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ArcLiftOfLocalizationData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E Formalism.ExponentWindows.E.IteratedPhiHomomorphisms
open PowerSeries
variable {O : Type} [CommRing O] {B : Base O} {n : ℕ} {V₁ V₂ : Type} [AddCommGroup V₁]
  [Module (PowerSeries O) V₁] [AddCommGroup V₂] [Module (PowerSeries O) V₂]
  {L₁ : Lat B n V₁} {L₂ : Lat B n V₂} {h : LatHom L₁ L₂} {c : ZMod n} {ell : ℕ}
  {Λ : PowerSeries O} {r₁ r₂ : ℕ} {S₁ : LevelData L₁ c ell Λ r₁} {S₂ : LevelData L₂ c ell Λ r₂}

theorem Formalism.ExponentWindows.E.IteratedPhiHomomorphisms.step4 (g : ℕ) (PP' : Polynomial O) (hP4c : L₁.GammaCongruentArc c ell Λ) (hEq : S₁.Equiv)
    (hK3 : S₁.K3a4 g PP') (hDc : S₁.DcFix) (hP4b : S₁.XMulIff) (z : ↥(L₁.W c ell Λ))
    (hz : ∀ s < ell, InSum (S₁.Dc s) (dv (B.p s ^ g) (S₁.Nl s)) (S₁.loc s z)) :
    polyAct PP' (L₁.γ c) (z : V₁) ∈ L₁.W c ell Λ ∧ L₁.Ic c (polyAct PP' (L₁.γ c) (z : V₁)) := by sorry
