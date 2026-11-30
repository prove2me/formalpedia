-- Prove2me | Theorems.hex_b2.hex_ed.Thm_UpperTheory_limit_compact_of_cofiltered_cartesian_affine_transition
-- name    : UpperTheory.limit_compact_of_cofiltered_cartesian_affine_transition
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T02:32:46.179809+00:00
-- url     : https://prove2.me/theorems/b2edd76d-9100-5fe2-9ea4-d638753d3932
-- title:
--   Upper Theory: limit compact of cofiltered cartesian affine transition
-- statement:
--   The Upper Theory construction uses the limit compact of cofiltered cartesian affine transition property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/LimitCompactOfCofilteredCartesianAffineTransitio.lean#L94-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/LimitCompactOfCofilteredCartesianAffineTransitio.lean#L94-L176

import Mathlib
import Definitions.hex_28.hex_f5.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_LimitCompactOfCofilteredCartesianAffineTransitio
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry

theorem UpperTheory.limit_compact_of_cofiltered_cartesian_affine_transition :
    ∀ (I : Type) [SmallCategory I] [IsCofiltered I] (B DZ DY : I ⥤ Scheme.{0})
        [∀ {i j : I} (f : i ⟶ j), IsAffineHom (B.map f)]
        (α : DZ ⟶ DY) (pZ : DZ ⟶ B) (pY : DY ⟶ B), α ≫ pY = pZ →
        (∀ {i j : I} (f : i ⟶ j), IsPullback (DZ.map f) (pZ.app i) (pZ.app j) (B.map f)) →
        (∀ {i j : I} (f : i ⟶ j), IsPullback (DY.map f) (pY.app i) (pY.app j) (B.map f)) →
        ∀ (cZ : Cone DZ) (_ : IsLimit cZ) (cY : Cone DY) (_ : IsLimit cY),
        (∀ i, CompactSpace (DZ.obj i)) → (∀ i, QuasiSeparatedSpace (DZ.obj i)) →
        (∀ i, CompactSpace (DY.obj i)) → (∀ i, QuasiSeparatedSpace (DY.obj i)) →
        ∀ (i0 : I), LocallyOfFinitePresentation (pZ.app i0) → LocallyOfFiniteType (pY.app i0) →
        ∀ (m : cZ.pt ⟶ cY.pt) [IsOpenImmersion m], (∀ i, cZ.π.app i ≫ α.app i = m ≫ cY.π.app i) →
        ∀ (j : I) (_ : j ⟶ i0) (V : (DY.obj j).Opens), IsCompact (V : Set (DY.obj j)) →
          α.app j ⁻¹ᵁ V = ⊤ → cY.π.app j ⁻¹ᵁ V = m.opensRange →
          ∃ (l : I) (_ : l ⟶ j), IsOpenImmersion (α.app l) := by sorry
