-- Prove2me | Theorems.hex_ca.hex_36.Thm_ClassicalSVK_classicalOpenCoverPushout
-- name    : ClassicalSVK.classicalOpenCoverPushout
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:57:36.195688+00:00
-- url     : https://prove2.me/theorems/ca36596e-dc41-50e7-801c-c4396c1e3f58
-- title:
--   Classical SVK: classical Open Cover Pushout
-- statement:
--   The Classical SVK construction uses the classical Open Cover Pushout property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/ClassicalSVK/Pushout.lean#L14-L234
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/ClassicalSVK/Pushout.lean#L14-L234

import Definitions.hex_0c.hex_75.Def_Lean4_path_descent_helpers
import Definitions.hex_dc.hex_c0.Def_ClassicalSVK_Bridge_Iso
import Definitions.hex_03.hex_a7.Def_ClassicalSVK_Pushout
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
open CategoryTheory.Limits
open scoped unitInterval FundamentalCategory
universe u
open ClassicalSVK

theorem ClassicalSVK.classicalOpenCoverPushout
    {X : Type u} [TopologicalSpace X] (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) :
    let i₁ : TopCat.of (U ∩ V : Set X) ⟶ TopCat.of U :=
      TopCat.ofHom ⟨(fun x => (⟨x.1, x.2.1⟩ : U)),
        Continuous.subtype_mk continuous_subtype_val (fun x => x.2.1)⟩
    let i₂ : TopCat.of (U ∩ V : Set X) ⟶ TopCat.of V :=
      TopCat.ofHom ⟨(fun x => (⟨x.1, x.2.2⟩ : V)),
        Continuous.subtype_mk continuous_subtype_val (fun x => x.2.2)⟩
    let j₁ : TopCat.of U ⟶ TopCat.of X := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
    let j₂ : TopCat.of V ⟶ TopCat.of X := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
    IsPushout
      (Grpd.forgetToCat.map (FundamentalGroupoid.fundamentalGroupoidFunctor.map i₁))
      (Grpd.forgetToCat.map (FundamentalGroupoid.fundamentalGroupoidFunctor.map i₂))
      (Grpd.forgetToCat.map (FundamentalGroupoid.fundamentalGroupoidFunctor.map j₁))
      (Grpd.forgetToCat.map (FundamentalGroupoid.fundamentalGroupoidFunctor.map j₂)) := by sorry
