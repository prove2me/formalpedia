-- Prove2me | Theorems.hex_ae.hex_b8.Thm_UpperTheory_V_Hi_spStab
-- name    : UpperTheory.V.Hi.spStab
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:16:24.408293+00:00
-- url     : https://prove2.me/theorems/aeb81b02-38d2-4632-8e6d-ae5fa6cba434
-- title:
--   Hi: sp Stab
-- statement:
--   The Hi construction uses the sp Stab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeckeAlgebras/OrdinaryHeckeCharacters/SpStab.lean#L148-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeckeAlgebras/OrdinaryHeckeCharacters/SpStab.lean#L148-L193

import Definitions.hex_1d.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_ContinuousTorusCharacter
import Definitions.hex_aa.hex_5b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_UOpLevel
import Definitions.hex_91.hex_72.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_UOpNat
import Definitions.hex_f8.hex_6d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_UOpMul
import Definitions.hex_d7.hex_a1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_IwMemMul
import Definitions.hex_33.hex_ec.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_SpStab
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Matrix UpperTheory.V.Hi

theorem UpperTheory.V.Hi.spStab :
    ∀ (Γ Ga Gp : Type) [Group Γ] [Group Ga] [Group Gp] (X : Frame Γ Ga Gp) (A : Type) [CommRing A] [IsCNL A] (m : ℕ) (τ : X.Ub →* GL (Fin m) A) (θ : X.I.T →* Aˣ), X.I.ContChar θ → (∀ a ∈ X.I.P, ∀ f ∈ X.Amb m θ, X.U A m a f ∈ X.Amb m θ) ∧ (∀ u, ∀ f ∈ X.Amb m θ, X.ra τ u f ∈ X.Amb m θ) ∧ (∀ a ∈ X.I.P, ∀ u f, X.ra τ u (X.U A m a f) = X.U A m a (X.ra τ u f)) ∧ (∀ U, ∀ a ∈ X.I.P, (∀ f ∈ X.Sp τ θ U, X.U A m a f ∈ X.Sp τ θ U) ∧ ∀ f ∈ X.Ord τ θ U, X.U A m a f ∈ X.Ord τ θ U) ∧ ∀ (U V K K' : Subgroup X.Ub) (x : X.Ub), (MulAction.orbit K (x : X.Ub ⧸ K')).Finite → (∀ f ∈ fixd (X.ra τ) V, dc (X.ra τ) K K' x f ∈ fixd (X.ra τ) U) → ∀ f ∈ X.Ord τ θ V, dc (X.ra τ) K K' x f ∈ X.Ord τ θ U := by sorry
