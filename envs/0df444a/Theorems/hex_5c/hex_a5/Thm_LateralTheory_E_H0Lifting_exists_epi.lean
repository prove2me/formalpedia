-- Prove2me | Theorems.hex_5c.hex_a5.Thm_LateralTheory_E_H0Lifting_exists_epi
-- name    : LateralTheory.E.H0Lifting.exists_epi
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:05:51.76362+00:00
-- url     : https://prove2.me/theorems/5ca51f1e-b35d-49ec-86ff-37edc80366e4
-- title:
--   H0 Lifting: exists epi
-- statement:
--   The H0 Lifting construction uses the exists epi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/H0Lifting.lean#L9-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/H0Lifting.lean#L9-L29

import Definitions.hex_d1.hex_4c.Def_Development_EtaleCohomology_EtaleSheaves_SheafIsomorphism_LeafShIsoOf
import Definitions.hex_36.hex_22.Def_Development_EtaleCohomology_EtaleSheaves_H0Lifting
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
open LateralTheory LateralTheory.E LateralTheory.E.H0Lifting
open LateralTheory.E.LeafDegCut LateralTheory.E.EtaleTopologySheaves LateralTheory.E.LeafShIsoPf

theorem LateralTheory.E.H0Lifting.exists_epi {A : Type*} [Category A] [Abelian A] [HasDerivedCategory A] (M : DerivedCategory A) :
    ∃ (Z : A) (φ : (DerivedCategory.singleFunctor A 0).obj Z ⟶ M),
      Epi ((DerivedCategory.homologyFunctor A 0).map φ) := by sorry
