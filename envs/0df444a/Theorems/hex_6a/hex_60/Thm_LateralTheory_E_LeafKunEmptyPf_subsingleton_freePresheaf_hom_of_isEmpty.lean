-- Prove2me | Theorems.hex_6a.hex_60.Thm_LateralTheory_E_LeafKunEmptyPf_subsingleton_freePresheaf_hom_of_isEmpty
-- name    : LateralTheory.E.LeafKunEmptyPf.subsingleton_freePresheaf_hom_of_isEmpty
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:49:26.640469+00:00
-- url     : https://prove2.me/theorems/6a6055db-fc50-5a94-9257-1d8ab4239fd7
-- title:
--   Leaf Kun Empty Pf: subsingleton free Presheaf hom of is Empty
-- statement:
--   The Leaf Kun Empty Pf construction uses the subsingleton free Presheaf hom of is Empty property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafKunEmptyPf.lean#L14-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafKunEmptyPf.lean#L14-L25

import Definitions.hex_0f.hex_0a.Def_Development_EtaleCohomology_EtaleSheaves_LeafKunGlobalCut
import Definitions.hex_f3.hex_8d.Def_Development_EtaleCohomology_EtaleSheaves_LeafKunEmptyPf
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
open GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.E LateralTheory.E.LeafKunEmptyPf
variable {R : Type} [CommRing R]

theorem LateralTheory.E.LeafKunEmptyPf.subsingleton_freePresheaf_hom_of_isEmpty (Z : Scheme.{0}) [IsEmpty Z] (M : Scheme.{0}ᵒᵖ ⥤ ModuleCat.{1} (ULift.{1} R))
    (hM : ∀ U : Scheme.{0}, IsEmpty U → Subsingleton (M.obj (op U))) :
    Subsingleton ((freeP R).obj (yoneda.obj Z) ⟶ M) := by sorry
