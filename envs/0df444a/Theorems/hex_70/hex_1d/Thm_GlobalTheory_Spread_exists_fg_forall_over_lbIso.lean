-- Prove2me | Theorems.hex_70.hex_1d.Thm_GlobalTheory_Spread_exists_fg_forall_over_lbIso
-- name    : GlobalTheory.Spread.exists_fg_forall_over_lbIso
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T02:08:26.10277+00:00
-- url     : https://prove2.me/theorems/701d106a-ca0c-5cb8-872c-b30dcbbbb18a
-- title:
--   Spread: exists fg forall over lb Iso
-- statement:
--   The Spread construction uses the exists fg forall over lb Iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/ExistsFgForallOverLbIso.lean#L80-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/ExistsFgForallOverLbIso.lean#L80-L95

import Mathlib
import Definitions.hex_32.hex_e8.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_FiniteDimensionalBase
import Definitions.hex_bf.hex_28.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsIsHomFamilyComplex
import Definitions.hex_bf.hex_01.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_MorphismsSpreadOutToFgSubalgebra
import Definitions.hex_bc.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_NonemptyIsLimitBaseChange
import Definitions.hex_09.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_LieCombBaseChange
import Definitions.hex_c3.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsFgForallOverLbIso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory
open GlobalTheory.Spread
variable {k A : Type} [Field k] [CommRing A] [Algebra k A] {B Z S : Scheme.{0}} (pB : B ⟶ Sp k) [QuasiCompact pB]
  [QuasiSeparated pB] (q : Z ⟶ S) [LocallyOfFinitePresentation q]

theorem GlobalTheory.Spread.exists_fg_forall_over_lbIso {R₁ : Subalgebra k A} (h₁ : R₁.FG) (y : Sp R₁ ⟶ S) {J : Type} [Finite J]
    (Φ : J → (pullback pB (spMap (algebraMap k A)) ⟶ Z))
    (hΦ : ∀ i, Φ i ≫ q = pullback.snd _ _ ≫ spMap R₁.val.toRingHom ≫ y)
    {L : J → LB Z} {M : J → LB B} (hL : ∀ i, (L i).IsLB) (hM : ∀ i, (M i).IsLB)
    (H : ∀ i, LBIso ((L i).pull (Φ i)) ((M i).pull (pullback.fst _ _))) :
    ∃ (R : Subalgebra k A) (h : R₁ ≤ R), R.FG ∧ ∀ i, ∃ ψ : pullback pB (spMap (algebraMap k R)) ⟶ Z,
      ψ ≫ q = pullback.snd _ _ ≫ spMap (Subalgebra.inclusion h).toRingHom ≫ y ∧ bcMap pB R.val ≫ ψ = Φ i ∧
      LBIso ((L i).pull ψ) ((M i).pull (pullback.fst _ _)) := by sorry
