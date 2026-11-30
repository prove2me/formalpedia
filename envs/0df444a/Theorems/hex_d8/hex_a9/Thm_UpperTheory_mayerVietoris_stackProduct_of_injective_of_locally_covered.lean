-- Prove2me | Theorems.hex_d8.hex_a9.Thm_UpperTheory_mayerVietoris_stackProduct_of_injective_of_locally_covered
-- name    : UpperTheory.mayerVietoris_stackProduct_of_injective_of_locally_covered
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T23:51:54.595585+00:00
-- url     : https://prove2.me/theorems/d8a96735-147a-4ee3-aa70-746c2e9363f6
-- title:
--   Upper Theory: mayer Vietoris stack Product of injective of locally covered
-- statement:
--   The Upper Theory construction uses the mayer Vietoris stack Product of injective of locally covered property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/MayerVietorisStackProductOfInjectiveOfLocallyCov.lean#L104-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/MayerVietorisStackProductOfInjectiveOfLocallyCov.lean#L104-L117

import Definitions.hex_33.hex_c3.Def_Development_AutomorphicArithmetic_BlowupCategories_SpanScale
import Definitions.hex_1e.hex_ec.Def_Development_AutomorphicArithmetic_BlowupCategories_AffC
import Definitions.hex_9a.hex_e1.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_IsIsoOfBijectiveOnSimplices
import Definitions.hex_8e.hex_da.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_MonoOfInjectiveOnSimplices
import Definitions.hex_47.hex_b9.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_IsPullbackOfUniqueSimplicesPullback
import Definitions.hex_e2.hex_02.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_SimplicesPullbackExistsUniqueOfMapEq
import Definitions.hex_5e.hex_65.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_MayerVietorisCoverOfMonoOfZariskiLocal
import Definitions.hex_2e.hex_23.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_MayerVietorisStackProductOfInjectiveOfLocallyCov
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC UpperTheory.Pbf UpperTheory.Blow

theorem UpperTheory.mayerVietoris_stackProduct_of_injective_of_locally_covered :
    ∀ (R : Type) [CommRing R] (E : Spc) {a₁ a₂ a : Act} (φ₁ : Act.Hom a₁ a) (φ₂ : Act.Hom a₂ a),
        (∀ A, Function.Injective (fun x : a₁.D.obj A => φ₁.d.app A x)) → (∀ A, Function.Injective (fun x : a₂.D.obj A => φ₂.d.app A x)) →
        (∀ A, Function.Bijective (fun g : a₁.G.obj A => φ₁.g.app A g)) → (∀ A, Function.Bijective (fun g : a₂.G.obj A => φ₂.g.app A g)) →
        (∀ (T : Scheme.{0}) (x : a.D.obj Γ(T, ⊤)), Loc T fun V g =>
          (∃ y, φ₁.d.app _ y = a.D.map g.appTop x) ∨ (∃ y, φ₂.d.app _ y = a.D.map g.appTop x)) →
        Cover2 R (Sp.map E φ₁) (Sp.map E φ₂) := by sorry
