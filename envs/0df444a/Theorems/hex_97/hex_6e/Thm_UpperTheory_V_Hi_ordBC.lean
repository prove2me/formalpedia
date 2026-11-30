-- Prove2me | Theorems.hex_97.hex_6e.Thm_UpperTheory_V_Hi_ordBC
-- name    : UpperTheory.V.Hi.ordBC
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T00:20:25.216665+00:00
-- url     : https://prove2.me/theorems/976e68e7-0a94-4bef-a38a-9f6eb13914df
-- title:
--   Hi: ord BC
-- statement:
--   The Hi construction uses the ord BC property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeckeAlgebras/OrdinaryHeckeCharacters/OrdBCMapOrd.lean#L198-L232
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeckeAlgebras/OrdinaryHeckeCharacters/OrdBCMapOrd.lean#L198-L232

import Definitions.hex_1d.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_ContinuousTorusCharacter
import Definitions.hex_ea.hex_80.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_OrdFree
import Definitions.hex_72.hex_58.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_OrdBCMapOrd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Matrix UpperTheory.V.Hi

theorem UpperTheory.V.Hi.ordBC :
    ∀ (Γ Ga Gp : Type) [Group Γ] [Group Ga] [Group Gp] (X : Frame Γ Ga Gp) (A : Type) [CommRing A] [IsCNL A] (m : ℕ) (τ : X.Ub →* GL (Fin m) A) (θ : X.I.T →* Aˣ), X.I.ContChar θ → ∀ (B : Type) [CommRing B] [IsCNL B] [Algebra A B] [IsLocalHom (algebraMap A B)], ∀ U, X.FinLevel U → X.Free τ θ U → ∃ j : X.Ord τ θ U →ₗ[A] X.Ord ((Matrix.GeneralLinearGroup.map (algebraMap A B)).comp τ) ((Units.map (algebraMap A B).toMonoidHom).comp θ) U, (∀ f, (j f : X.Fn B m) = X.mapFn (f : X.Fn A m)) ∧ IsBaseChange B j := by sorry
