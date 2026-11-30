-- Prove2me | Theorems.hex_59.hex_0e.Thm_GlobalTheory_MatrixBundle_sq_eq_of_weilIs
-- name    : GlobalTheory.MatrixBundle.sq_eq_of_weilIs
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:47:04.813361+00:00
-- url     : https://prove2.me/theorems/590eac2e-01d2-4a54-b43b-63232ed6367d
-- title:
--   Matrix Bundle: sq eq of weil Is
-- statement:
--   The Matrix Bundle construction uses the sq eq of weil Is property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/EqOneOfUnimodular.lean#L247-L312
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/EqOneOfUnimodular.lean#L247-L312

import Mathlib
import Definitions.hex_c6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHeckeQuotientTriple
import Definitions.hex_af.hex_70.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LineBundleIsoLinCombSymmBiadditiveSubstitution
import Definitions.hex_6a.hex_93.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaLinComb
import Definitions.hex_fa.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EqOneOfUnimodular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory GlobalTheory.MatrixBundle
open CechPic
variable {S : Scheme.{0}} {A G : Over S} {n : ℕ}
variable [GrpObj A] [IsCommMonObj A] [GrpObj G] {P : LB (A ⊗ A).left} (hP : P.IsLB) {pr : Fin n → (G ⟶ A)}
  {W : Matrix (Fin n) (Fin n) ℤ}
variable (hb : IsSymBilin (cls P hP)) (hpr : ∀ u, IsMonHom (pr u))
include hb hpr

theorem GlobalTheory.MatrixBundle.sq_eq_of_weilIs (hG : Out.GlobalFnsSt) (hA : IsAbelianScheme G) {k : ℤ} {T : Over S} {Λ : Type}
    [AddCommGroup Λ] (l : Λ → (T ⟶ A)) (hl : ∀ a b, l (a + b) = l a * l b) (ω : Λ → Λ → ℤ)
    (hω₁ : ∀ a a' b, ω (a + a') b = ω a b + ω a' b) (hω₂ : ∀ a b b', ω a (b + b') = ω a b + ω a b')
    (ξ : Γ(T.left, ⊤)ˣ)
    (hw : ∀ a b, Out.WeilIs A (P.pull (lift (𝟙 A) (𝟙 A)).left) k (l a) (l b) (ξ ^ (2 * ω a b)))
    {x y : T ⟶ G} {α β : Fin n → Λ} (hx : ∀ u, x ≫ pr u = l (α u)) (hy : ∀ u, y ≫ pr u = l (β u))
    {c : Γ(T.left, ⊤)ˣ} (hc : Out.WeilIs G (matLB P pr W) k x y c) :
    c ^ 2 = ξ ^ (2 * ∑ u, ∑ v, (W + W.transpose) u v * ω (α u) (β v)) := by sorry
