-- Prove2me | Theorems.hex_aa.hex_2c.Thm_UpperTheory_limit_of_cofiltered_affine_base_change_squares
-- name    : UpperTheory.limit_of_cofiltered_affine_base_change_squares
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T02:32:46.212319+00:00
-- url     : https://prove2.me/theorems/aa2c7251-4d13-5c2c-b36b-9b8385142262
-- title:
--   Upper Theory: limit of cofiltered affine base change squares
-- statement:
--   The Upper Theory construction uses the limit of cofiltered affine base change squares property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/LimitOfCofilteredAffineBaseChangeSquares.lean#L26-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/LimitOfCofilteredAffineBaseChangeSquares.lean#L26-L54

import Mathlib
import Definitions.hex_92.hex_6c.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_LimitOfCofilteredAffineBaseChangeSquares
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry

theorem UpperTheory.limit_of_cofiltered_affine_base_change_squares :
    ∀ (I : Type) [SmallCategory I] [IsCofiltered I] (B DZ DY : I ⥤ Scheme.{0})
        [∀ {i j : I} (f : i ⟶ j), IsAffineHom (B.map f)]
        (α : DZ ⟶ DY) (pZ : DZ ⟶ B) (pY : DY ⟶ B), α ≫ pY = pZ →
        (∀ {i j : I} (f : i ⟶ j), IsPullback (DZ.map f) (pZ.app i) (pZ.app j) (B.map f)) →
        (∀ {i j : I} (f : i ⟶ j), IsPullback (DY.map f) (pY.app i) (pY.app j) (B.map f)) →
        ∀ (cZ : Cone DZ) (_ : IsLimit cZ) (cY : Cone DY) (_ : IsLimit cY),
        (∀ i, CompactSpace (DZ.obj i)) → (∀ i, QuasiSeparatedSpace (DZ.obj i)) →
        (∀ i, CompactSpace (DY.obj i)) → (∀ i, QuasiSeparatedSpace (DY.obj i)) →
        ∀ (i0 : I) (m : cZ.pt ⟶ cY.pt) [IsOpenImmersion m], (∀ i, cZ.π.app i ≫ α.app i = m ≫ cY.π.app i) →
        ∃ (j : I) (_ : j ⟶ i0) (V : (DY.obj j).Opens), IsCompact (V : Set (DY.obj j)) ∧
          α.app j ⁻¹ᵁ V = ⊤ ∧ cY.π.app j ⁻¹ᵁ V = m.opensRange := by sorry
