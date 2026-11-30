-- Prove2me | Theorems.hex_4f.hex_d6.Thm_GlobalTheory_GrpSpread_exists_fg_descent
-- name    : GlobalTheory.GrpSpread.exists_fg_descent
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T15:00:20.733175+00:00
-- url     : https://prove2.me/theorems/4fd61bbc-e024-567d-8a28-8189ca27f1b0
-- title:
--   Grp Spread: exists fg descent
-- statement:
--   The Grp Spread construction uses the exists fg descent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/GrpObjDescendsToFgSubalgebra.lean#L207-L231
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/GrpObjDescendsToFgSubalgebra.lean#L207-L231

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_bf.hex_01.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_MorphismsSpreadOutToFgSubalgebra
import Definitions.hex_2b.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GrpObjOfDenseOpen
import Definitions.hex_4a.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_GrpObjDescendsToFgSubalgebra
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.GrpSpread
open GrpDense
variable {Z U : Scheme.{0}} {j : U ⟶ Z}
variable {G : Over Z} {A : Over U} {φ : A.left ⟶ G.left}

theorem GlobalTheory.GrpSpread.exists_fg_descent {k V : Type} [CommRing k] [CommRing V] [Algebra k V] {B B' X : Scheme.{0}}
    (pB : B ⟶ Sp k) [QuasiCompact pB] [QuasiSeparated pB] (p : X ⟶ Sp k) [LocallyOfFinitePresentation p]
    {q' : B' ⟶ Sp V} {b : B' ⟶ B} (hb : IsPullback b q' pB (spMap (algebraMap k V))) (f : B' ⟶ X)
    (hf : f ≫ p = b ≫ pB) :
    ∃ R : Subalgebra k V, R.FG ∧ ∀ (R' : Subalgebra k V), R ≤ R' → ∀ (B₁ : Scheme.{0}) (q₁ : B₁ ⟶ Sp R')
      (b₁ : B₁ ⟶ B) (c : B' ⟶ B₁), b₁ ≫ pB = q₁ ≫ spMap (algebraMap k R') → c ≫ b₁ = b →
      c ≫ q₁ = q' ≫ spMap R'.val.toRingHom →
      ∃ g : B₁ ⟶ X, c ≫ g = f ∧ g ≫ p = q₁ ≫ spMap (algebraMap k R') := by sorry
