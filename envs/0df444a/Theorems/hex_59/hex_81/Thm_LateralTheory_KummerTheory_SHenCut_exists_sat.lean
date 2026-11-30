-- Prove2me | Theorems.hex_59.hex_81.Thm_LateralTheory_KummerTheory_SHenCut_exists_sat
-- name    : LateralTheory.KummerTheory.SHenCut.exists_sat
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:23:52.392267+00:00
-- url     : https://prove2.me/theorems/5981e474-853d-59eb-9c06-968147e2a5d2
-- title:
--   SHen Cut: exists sat
-- statement:
--   The SHen Cut construction uses the exists sat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/SHenCut.lean#L60-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/SHenCut.lean#L60-L82

import Definitions.hex_ef.hex_35.Def_Development_EtaleCohomology_KummerTheory_InjSlice
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.Algebra.Category.CommAlgCat.FiniteType
import Mathlib.CategoryTheory.Limits.MorphismProperty
import Mathlib.CategoryTheory.Functor.Flat
import Definitions.hex_03.hex_8c.Def_Development_EtaleCohomology_KummerTheory_SHenCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits GlobalTheory.EtC
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.SHenCut

theorem LateralTheory.KummerTheory.SHenCut.exists_sat {R Ω : CommRingCat.{0}} (s : R ⟶ Ω) : ∃ (J : Type) (_ : SmallCategory J) (_ : IsFiltered J)
    (D : J ⥤ CommRingCat.{0}) (u : (Functor.const J).obj R ⟶ D) (e : D ⟶ (Functor.const J).obj Ω),
    Sat D (Cocone.mk Ω e) ∧ ∀ j, (u.app j).hom.Etale ∧ u.app j ≫ e.app j = s := by sorry
