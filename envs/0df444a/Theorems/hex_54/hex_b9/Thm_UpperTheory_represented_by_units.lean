-- Prove2me | Theorems.hex_54.hex_b9.Thm_UpperTheory_represented_by_units
-- name    : UpperTheory.represented_by_units
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:31:47.052583+00:00
-- url     : https://prove2.me/theorems/54b92846-935b-5579-967a-02b304a6e270
-- title:
--   Upper Theory: represented by units
-- statement:
--   The Upper Theory construction uses the represented by units property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/RepresentedByUnits.lean#L60-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/RepresentedByUnits.lean#L60-L77

import Mathlib
import Definitions.hex_24.hex_69.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_BothToSecondRelation
import Definitions.hex_58.hex_e8.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_RepresentedByUnits
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.t_E6Cut UpperTheory.Aff
open UpperTheory

theorem UpperTheory.represented_by_units :
    ∀ {B : Type} [CommRing B] (J : Ideal B) (U : (Spec (CommRingCat.of B)).Opens), IsCompl' J U → ∀ (P : PSh) (ψ : ∀ T : Scheme.{0}, P.obj (op T) → (B →+* Γ(T, ⊤))), (∀ {T T' : Scheme.{0}} (f : T' ⟶ T) (x : P.obj (op T)), ψ T' (P.map f.op x) = f.appTop.hom.comp (ψ T x)) → (∀ (T : Scheme.{0}) (x : P.obj (op T)), J.map (ψ T x) = ⊤) → (∀ (T : Scheme.{0}) (ξ : B →+* Γ(T, ⊤)), J.map ξ = ⊤ → ∃! x, ψ T x = ξ) → ∃ φ : P ⟶ yoneda.obj (U : Scheme.{0}), (∀ (T : Scheme.{0}) (x : P.obj (op T)), φ.app (op T) x ≫ U.ι = specOf (ψ T x)) ∧ ∀ T : Scheme.{0}, IsAffine T → Function.Bijective (φ.app (op T)) := by sorry
