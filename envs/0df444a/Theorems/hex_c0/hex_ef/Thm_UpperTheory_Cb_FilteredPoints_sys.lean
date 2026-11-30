-- Prove2me | Theorems.hex_c0.hex_ef.Thm_UpperTheory_Cb_FilteredPoints_sys
-- name    : UpperTheory.Cb.FilteredPoints.sys
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T21:56:00.819994+00:00
-- url     : https://prove2.me/theorems/c0efa05e-1561-52a8-aae6-45976239af00
-- title:
--   Filtered Points: sys
-- statement:
--   The Filtered Points construction uses the sys property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/SepClosedPointFilteredEtaleColimit.lean#L126-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/SepClosedPointFilteredEtaleColimit.lean#L126-L158

import Mathlib
import Definitions.hex_31.hex_f6.Def_Development_EtaleCohomology_EtaleSheaves_LeafSHSysPf
import Definitions.hex_01.hex_00.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_SepClosedPointFilteredEtaleColimit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits TensorProduct
noncomputable section
open UpperTheory UpperTheory.Cb UpperTheory.Cb.FilteredPoints
variable {R Ω : Type} [CommRing R] [Field Ω] [Algebra R Ω]

theorem UpperTheory.Cb.FilteredPoints.sys (R : CommRingCat.{0}) (p : PrimeSpectrum R) (Ω : Type) [Field Ω] [IsSepClosed Ω]
    [Algebra R Ω] (hk : RingHom.ker (algebraMap R Ω) = p.asIdeal) :
    ∃ (J : Type) (_ : SmallCategory J) (_ : IsFiltered J) (D : J ⥤ CommRingCat.{0})
      (u : ∀ j, R ⟶ D.obj j),
      (∀ {j j' : J} (g : j ⟶ j'), u j ≫ D.map g = u j') ∧ (∀ j, (u j).hom.Etale) ∧
      (∀ j, ∃ q : PrimeSpectrum (D.obj j), q.comap (u j).hom = p) ∧
      ∃ (c : Cocone D), Nonempty (IsColimit c) ∧ LateralTheory.E.LeafSHSysPf.Cof D c := by sorry
