-- Prove2me | Theorems.hex_54.hex_21.Thm_Formalism_ExponentWindows_E_LC_core
-- name    : Formalism.ExponentWindows.E.LC.core
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T22:06:28.440847+00:00
-- url     : https://prove2.me/theorems/5421a1a6-2b1c-4ddf-b900-4b7259408006
-- title:
--   LC: core
-- statement:
--   The LC construction uses the core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/LemmaCFull.lean#L384-L433
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/LemmaCFull.lean#L384-L433

import Mathlib
import Definitions.hex_19.hex_93.Def_Formalism_DistinguishedUnitIdeals_LemmaCFull
import Definitions.hex_b6.hex_3f.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LinExtEqZeroOfMemExt
import Definitions.hex_b1.hex_dd.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LevelsModConstIffOfNoDown
import Definitions.hex_9d.hex_f8.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ArcLiftOfLocalizationData
import Definitions.hex_0c.hex_51.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LemmaCFull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E Formalism.ExponentWindows.E.LC
open PowerSeries
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {B : Base O} {n : ℕ}
  {V₁ V₂ : Type} [AddCommGroup V₁] [Module (PowerSeries O) V₁] [AddCommGroup V₂]
  [Module (PowerSeries O) V₂] {L₁ : Lat B n V₁} {L₂ : Lat B n V₂} {h : LatHom L₁ L₂} {c : ZMod n}
  {ell : ℕ} {Λ : PowerSeries O} {r₁ r₂ : ℕ} {S₁ : LevelData L₁ c ell Λ r₁}
  {S₂ : LevelData L₂ c ell Λ r₂}

theorem Formalism.ExponentWindows.E.LC.core (ϖ : O) (hϖ : Irreducible ϖ) (m : LevelMap h S₁ S₂) (H b : ℕ → ℕ) (kind : ℕ → Kind)
    (U₁ : ℕ → Submodule O (Fin r₁ → O)) (U₂ : ℕ → Submodule O (Fin r₂ → O)) (g sig rr : ℕ)
    (hset : LevelModelSetting ϖ B.ℓ ell B.p H b kind U₁ U₂)
    (hRD₁ : S₁.RD g) (hRD₂ : S₂.RD g) (hPa₁ : S₁.Partner sig) (hPa₂ : S₂.Partner sig)
    (hP3₁ : S₁.P3) (hP3₂ : S₂.P3) (hP4a₁ : S₁.DivisibleIff g) (hP4a₂ : S₂.DivisibleIff g)
    (hBr₁ : S₁.Bridge ϖ H b kind U₁) (hBr₂ : S₂.Bridge ϖ H b kind U₂) (hFl : S₂.FlReg ϖ H)
    (hMap : m.MapFl) (hP4d : h.LiftsDivisible c ell g rr)
    (s₀ s₁ : ℕ) (hs₁ : s₁ < ell) (hk1 : kind s₁ = Kind.up)
    (hk0 : kind s₀ = Kind.down) (hthin : ∀ s < ell, s ≠ s₀ → s ≠ s₁ → kind s = Kind.thin)
    (e : Fin r₂ → O) (he : e ∈ U₂ s₁) (lam : (Fin r₂ → O) →ₗ[O] O) (a : O)
    (ha : ∀ v ∈ U₁ s₁, lam (m.prL v) ∈ Ideal.span {a}) :
    C (lam e) * (C ((B.ℓ : O) ^ (2 * sig + rr)) * B.Th ell g ^ 2 * B.p s₀ ^ b s₀) ∈
      Ideal.span {C a, B.p s₁ ^ b s₁} := by sorry
