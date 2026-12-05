-- Prove2me | Theorems.hex_d1.hex_12.Thm_WeilConjectures_CurveTrace_Nonreduced_isIso_app_of_free_abelian_presentations
-- name    : WeilConjectures.CurveTrace.Nonreduced.isIso_app_of_free_abelian_presentations
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:05:53.313319+00:00
-- url     : https://prove2.me/theorems/d1128d74-455e-5a0c-bb17-65b0c0714f0c
-- title:
--   A natural transformation of functors on abelian groups is an isomorphism if it is so on $\mathbb Z$ and both functors preserve sums and cokernels
-- statement:
--   Let $L,H:\mathrm{Ab}\to\mathcal D$ be functors and $\tau:L\to H$ a natural transformation with $\tau_{\mathbb Z}$ an isomorphism. If $L$ and $H$ preserve all coproducts of copies of $\mathbb Z$ and the cokernels of all maps between free abelian groups, then $\tau_A$ is an isomorphism for every abelian group $A$.
-- source:
--   No published statement of this exact form was found in SGA 4, SGA 4½, Freitag–Kiehl or the Stacks Project; auxiliary lemma of this formalization (presentation of an abelian group by free groups); it is used for the comparison of SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, 1.1.3.4, p. 306. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
universe u
local notation "Z" => (AddCommGrpCat.of (ULift ℤ))

theorem WeilConjectures.CurveTrace.Nonreduced.isIso_app_of_free_abelian_presentations
    {D : Type*} [Category* D] {L H : AddCommGrpCat.{u} ⥤ D} (τ : L ⟶ H)
    [IsIso (τ.app Z)]
    (lSum : ∀ I : Type u, PreservesColimit (Discrete.functor (fun _ : I => Z)) L)
    (hSum : ∀ I : Type u, PreservesColimit (Discrete.functor (fun _ : I => Z)) H)
    (lCoker : ∀ {I J : Type u} (f : AddCommGrpCat.free.obj I ⟶ AddCommGrpCat.free.obj J),
      PreservesColimit (parallelPair f 0) L)
    (hCoker : ∀ {I J : Type u} (f : AddCommGrpCat.free.obj I ⟶ AddCommGrpCat.free.obj J),
      PreservesColimit (parallelPair f 0) H)
    (A : AddCommGrpCat.{u}) : IsIso (τ.app A) := by sorry
