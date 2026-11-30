-- Prove2me | Theorems.hex_7b.hex_2a.Thm_UpperTheory_totalHomComplex_isKInjective_of_bounded_injective
-- name    : UpperTheory.totalHomComplex_isKInjective_of_bounded_injective
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:53:40.40136+00:00
-- url     : https://prove2.me/theorems/7b2adae8-b5cb-4749-9a9a-9a10e13c0284
-- title:
--   Upper Theory: total Hom Complex is KInjective of bounded injective
-- statement:
--   The Upper Theory construction uses the total Hom Complex is KInjective of bounded injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/TotalHomComplexIsKInjectiveOfBoundedInjective.lean#L6-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/TotalHomComplexIsKInjectiveOfBoundedInjective.lean#L6-L22

import Mathlib
import Definitions.hex_b2.hex_f8.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_CompLeft
import Definitions.hex_9b.hex_de.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_TotalHomComplexIsKInjectiveOfBoundedInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex CochainComplex.HomComplex
open LateralTheory.E.EtaleTopologySheaves LateralTheory.E.LeafGhostCut UpperTheory.Et.Loc

theorem UpperTheory.totalHomComplex_isKInjective_of_bounded_injective :
    ∀ (q : ℕ) {B : Scheme.{0}} (C : B.Etale ⥤ Cx (ZMod q)) (I : Cx (ZMod q)) (h : ∀ n, Presheaf.IsSheaf (EtTop B) (TP C I n)), (∀ n, Injective (⟨TP C I n, h n⟩ : SShv B q)) → (∀ (U : B.Etale) (n : ℤ), 0 < n → IsZero ((C.obj U).X n)) → (∀ n : ℤ, n < 0 → IsZero (I.X n)) → (TC C I h).IsKInjective := by sorry
